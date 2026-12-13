#!/usr/bin/env python3
"""Prepare the pinned OpenAI sources and optionally fetch a targeted mathlib cache."""

import argparse
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
URL = "https://github.com/openai/math.git"
LINK = ROOT / "OAI"
LOCAL = ROOT / ".deps" / "math"
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(.+)$")
TOKEN = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
BLOCK = re.compile(r"/-|-/")


def import_rows(source):
    """Read the import syntax of this pinned tree, ignoring comments and strings."""
    parts, pos = [], 0
    while match := TOKEN.search(source, pos):
        parts.append(source[pos:match.start()])
        end = match.end()
        if match.group() == "/-":
            depth = 1
            while depth:
                delim = BLOCK.search(source, end)
                if delim is None:
                    raise ValueError("Unclosed block comment")
                depth += 1 if delim.group() == "/-" else -1
                end = delim.end()
        parts.append(" " + "\n" * source.count("\n", match.start(), end))
        pos = end
    parts.append(source[pos:])
    return IMPORT.finditer("".join(parts))


def imports(source):
    for row in import_rows(source):
        yield from row.group(1).split()


def import_signature(source):
    """Keep exposure, phase and `all` modifiers when auditing proof changes."""
    return [row.group(0).split() for row in import_rows(source)]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def linked_checkout():
    """Return the checkout containing the linked sources we verify before staging."""
    if not LINK.is_symlink():
        raise SystemExit("Expected an OAI symlink. Run python3 scripts/prepare.py first")
    target = LINK.resolve(strict=True)
    repo = target.parent.parent
    if target != repo / "lean" / "OAI":
        raise SystemExit(f"Invalid OAI link target {target}")
    return repo


def checkout():
    if LINK.is_symlink():
        return linked_checkout()
    if not LOCAL.exists():
        LOCAL.parent.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=LOCAL.parent) as tmp:
            repo = Path(tmp) / "math"
            repo.mkdir()
            git(repo, "init", "-q")
            git(repo, "remote", "add", "origin", URL)
            git(repo, "config", "remote.origin.promisor", "true")
            git(repo, "config", "remote.origin.partialclonefilter", "blob:none")
            git(repo, "sparse-checkout", "init", "--cone")
            git(repo, "sparse-checkout", "set", "lean/OAI/NumberTheory/Transcendence",
                "lean/OAI/NumberTheory/Approximation")
            git(repo, "fetch", "--depth=1", "--filter=blob:none", "origin", REV)
            git(repo, "checkout", "--detach", REV)
            repo.rename(LOCAL)
    return LOCAL


def check_checkout(repo):
    if git(repo, "rev-parse", "HEAD").decode().strip() != REV:
        raise SystemExit(f"Expected {repo} to be at {REV}")
    pinned = git(repo, "show", f"{REV}:lean/lean-toolchain")
    if pinned.strip() != (ROOT / "lean-toolchain").read_bytes().strip():
        raise SystemExit("Lean toolchain differs from upstream")
    packages = json.loads(git(repo, "show", f"{REV}:lean/lake-manifest.json"))["packages"]
    versions = {p["name"]: (p["url"], p["rev"]) for p in packages if p["type"] == "git"}
    versions["OAI"] = (URL, REV)
    for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        if versions.get(p["name"]) != (p["url"], p["rev"]):
            raise SystemExit(f"Dependency mismatch for {p['name']}")
    files = {}
    for entry in git(repo, "ls-tree", "-rz", REV, "--", "lean/OAI/NumberTheory").split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            files[path.decode()] = meta.split()[-1].decode()
    return files


@contextmanager
def cache_lock():
    (ROOT / ".lake").mkdir(exist_ok=True)
    with (ROOT / ".lake" / "tate-build.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Another build is using this cache")
        yield


def patch_source(data, rel, patch):
    """Apply a reviewed diff in isolation. The upstream checkout stays untouched."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / rel
        path.parent.mkdir(parents=True)
        path.write_bytes(data)
        subprocess.run(["git", "apply", "--no-index", "--whitespace=error", str(patch)],
                       cwd=tmp, check=True)
        changed = path.read_bytes()
    if data == changed or import_signature(data.decode()) != import_signature(changed.decode()):
        raise SystemExit(f"Empty patch or changed imports in {patch}")
    return changed


def stage(rel, data):
    """Stage just the reachable Lean sources, replacing stale copies atomically."""
    dest = ROOT / ".deps" / "lean" / rel
    if dest.resolve() != dest:
        raise SystemExit(f"Unexpected symlink in the staged source path {dest}")
    if dest.is_file() and dest.read_bytes() == data:
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as tmp:
        tmp.write(data)
    os.replace(tmp.name, dest)


def source_options(parser):
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pristine", action="store_true", help="use unmodified upstream proofs")
    mode.add_argument("--low-memory", action="store_true",
                      help="also apply the optional patches for smaller machines")


def proof_patch(name, *, pristine, low_memory):
    """Choose at most one patch per module. Every patch targets the pinned source."""
    if pristine:
        return None
    base = ROOT / "patches" / (name + ".patch")
    extra = base.parent / "low-memory" / base.name
    if low_memory and extra.is_file():
        if base.is_file():
            raise SystemExit(f"Conflicting patches for {name}")
        return extra
    return base if base.is_file() else None


def dependencies(repo, modules, *, pristine=False, low_memory=False):
    """Check Git blobs for every reachable OpenAI import and collect mathlib imports."""
    files = check_checkout(repo)
    pending, checked, mathlib = list(modules), set(), set()
    while pending:
        name = pending.pop()
        if name in checked:
            continue
        family = name.split(".")[0]
        if family == "Mathlib":
            mathlib.add(name)
            continue
        if family in {"Lean", "Init", "Std"}:
            continue
        if (family not in {"Tate", "OAI", "ComparatorChallenges"}
                or not all(x.isidentifier() for x in name.split("."))):
            raise SystemExit(f"Unexpected module {name!r}")
        rel = name.replace(".", "/") + ".lean"
        if family == "OAI":
            data = (repo / "lean" / rel).read_bytes()
            digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            if files.get("lean/" + rel) != digest:
                raise SystemExit(f"Modified or unpinned source {rel}")
            patch = proof_patch(name, pristine=pristine, low_memory=low_memory)
            if patch is not None:
                data = patch_source(data, rel, patch)
                print(f"Applied {patch.relative_to(ROOT)} to the local build copy.", flush=True)
            stage(rel, data)
        else:
            data = (ROOT / rel).read_bytes()
        checked.add(name)
        pending.extend(imports(data.decode()))
    print(f"Checked {sum(m.startswith('OAI.') for m in checked)} OpenAI source files "
          f"at {REV}. Found {len(mathlib)} direct mathlib imports.", flush=True)
    return sorted(mathlib)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="existing openai/math checkout")
    source_options(parser)
    parser.add_argument("--cache", action="store_true", help="fetch targeted mathlib cache")
    parser.add_argument("modules", nargs="*", default=["Tate"], help="Lean modules to prepare")
    args = parser.parse_args()
    repo = (args.checkout or checkout()).resolve()
    target = repo / "lean" / "OAI"
    if LINK.is_symlink() or LINK.exists():
        if linked_checkout() != repo:
            raise SystemExit(f"{LINK} already exists and does not point at {target}")
    deps = dependencies(repo, args.modules, pristine=args.pristine, low_memory=args.low_memory)
    if not LINK.is_symlink():
        LINK.symlink_to(target, target_is_directory=True)
    if args.cache and deps:
        os.environ.setdefault("LEAN_NUM_THREADS", "2")
        subprocess.run(["lake", "-f", "lakefile.staged.lean", "exe", "cache", "get", *deps], cwd=ROOT, check=True)


if __name__ == "__main__":
    with cache_lock():
        main()

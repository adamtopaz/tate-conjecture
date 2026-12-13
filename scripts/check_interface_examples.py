#!/usr/bin/env python3
"""Offline controls for CheckInterfaces.lean. Needs only the pinned Lean toolchain."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

CHECK = Path(__file__).with_name("CheckInterfaces.lean").resolve()


def example(value="3", ty="x = x", *, extra="", proof="rfl", imports=""):
    return (f"module\n{imports}\n@[expose] public section\n"
            f"def x : Nat := {value}\n"
            f"theorem y : {ty} := by {proof}\n"
            f"def z (k : Nat) := k\n{extra}\n")


def compile_example(base, source):
    base.mkdir()
    src = base / "Sample.lean"
    src.write_text(source)
    run(["lean", "-j1", "-M1500", "-R", base, "-o", src.with_suffix(".olean"), src],
        check=True, timeout=60)


def check():
    examples = [
        ("same", example(), None),
        ("proof", example(proof="exact Eq.symm (Eq.refl x)"), None),
        ("beta-zeta", example("let f (a : Nat) := a; f 3", "(fun t : Nat => t) x = x"), None),
        ("body", example("4"), "body of x"),
        ("type", example(ty="3 = 3"), "type of y"),
        ("binder", example().replace("(k : Nat)", "{k : Nat}"), "type of z"),
        ("named", example("Nat.succ 2"), "body of x"),
        ("extra", example(extra="theorem more : x = 3 := rfl"), "Additional declaration"),
        ("missing", example().replace("theorem y : x = x := by rfl", ""), "Missing declaration y"),
        ("import", example(imports="import Lean.Util.Path"), "imports changed"),
    ]
    with TemporaryDirectory() as tmp:
        ref = Path(tmp) / "reference"
        compile_example(ref, example())
        for name, source, reason in examples:
            dest = Path(tmp) / name
            compile_example(dest, source)
            result = run(["lean", "-j1", "-M3000", "--run", CHECK, ref, dest, "Sample"],
                         text=True, capture_output=True, timeout=60)
            log = result.stdout + result.stderr
            if ((result.returncode == 0) != (reason is None)
                    or (reason or "definition bodies agree") not in log):
                raise RuntimeError(f"Unexpected result for {name} (exit {result.returncode})\n{log}")
            print(name, "accepted" if reason is None else "rejected", flush=True)


if __name__ == "__main__":
    check()

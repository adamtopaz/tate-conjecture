"""Small offline regression tests, independent of any Lean build or network."""

import json
from pathlib import Path
from subprocess import run
import signal
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, call, patch

import build
import prepare


class ProjectChecks(unittest.TestCase):
    def test_comparator_configs(self):
        """Check the audit surface. Comparator checks the elaborated declarations."""
        folder = prepare.ROOT / "ComparatorChallenges" / "TateDivisors"
        module = "ComparatorChallenges.TateDivisors"
        endpoints = ["TateDivisors.projective", "TateDivisors.quasiProjective"]
        for name, roots in [("main", endpoints), ("projective", endpoints[:1])]:
            config = json.loads((folder / f"{name}.json").read_text())
            self.assertEqual(config, {
                "challenge_module": module + ".Challenge",
                "solution_module": module + ".Solution",
                "theorem_names": roots,
                "definition_names": [],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                "enable_nanoda": False,
            })
        challenge = (folder / "Challenge.lean").read_text()
        solution = (folder / "Solution.lean").read_text()
        imports = list(prepare.imports(challenge))
        self.assertTrue(imports)
        for dep in imports:
            self.assertTrue(dep.startswith(("Mathlib.", "OAI.NumberTheory.Transcendence.Deep.",
                                            "OAI.NumberTheory.Transcendence.Geo.")), dep)
        self.assertEqual(list(prepare.imports(solution)), imports + ["Tate.Divisors"])
        self.assertEqual(challenge.count("sorry"), len(endpoints))
        self.assertNotIn("sorry", solution)
        start = "namespace TateDivisors"
        definitions = challenge.split(start, 1)[1].split("variable [CharZero", 1)[0].strip()
        self.assertIn(definitions, solution)

        def hypotheses(source):
            return source[source.index("variable [CharZero"):].split("\n\n", 1)[0]

        self.assertEqual(hypotheses(challenge), hypotheses(solution))
        for root in endpoints:
            header = "theorem " + root.split(".")[-1] + " "
            signature = header + challenge.split(header, 1)[1].split(":= by", 1)[0] + ":= by"
            self.assertIn(signature + "\n  sorry", challenge)
            self.assertIn(signature, solution)

    def test_imports(self):
        text = ('module\n/- /- inner -/\nimport Bad.A\n-/\n'
                'public import OAI.A -- import Bad.B\n'
                'import all OAI.B\npublic meta import Lean Mathlib.C\n'
                'def msg := "import Bad.C"\n')
        self.assertEqual(list(prepare.imports(text)), ["OAI.A", "OAI.B", "Lean", "Mathlib.C"])

    def test_import_modifiers(self):
        for modifier in ("public import", "import all", "meta import", "public meta import"):
            self.assertNotEqual(prepare.import_signature(f"{modifier} OAI.A"),
                                prepare.import_signature("import OAI.A"))

    def test_checkout_and_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = root / "origin"
            source = Path("lean/OAI/NumberTheory/Transcendence/A.lean")
            (repo / source).parent.mkdir(parents=True)
            (repo / source).write_text("import Mathlib.Data.Real.Basic\n")
            (root / "Tate.lean").write_text("public import OAI.NumberTheory.Transcendence.A\n")
            for d in (root, repo / "lean"):
                (d / "lean-toolchain").write_text("example")
                (d / "lake-manifest.json").write_text('{"packages": []}')
            run(["git", "init", "-q"], cwd=repo, check=True)
            prepare.git(repo, "config", "uploadpack.allowFilter", "true")
            prepare.git(repo, "add", "lean")
            prepare.git(repo, "-c", "user.name=Test", "-c", "user.email=test@example.org",
                        "commit", "-qm", "test fixture")
            rev = prepare.git(repo, "rev-parse", "HEAD").decode().strip()
            with patch.multiple(prepare, LINK=root / "OAI", LOCAL=root / ".deps" / "math",
                                ROOT=root, URL=repo.as_uri(), REV=rev):
                local = prepare.checkout()
                self.assertEqual(prepare.dependencies(local, ["Tate"]), ["Mathlib.Data.Real.Basic"])
                staged = root / ".deps" / source
                extra = root / "patches/low-memory/OAI.NumberTheory.Transcendence.A.patch"
                extra.parent.mkdir(parents=True)
                extra.write_text("--- a/OAI/NumberTheory/Transcendence/A.lean\n"
                                 "+++ b/OAI/NumberTheory/Transcendence/A.lean\n"
                                 "@@ -1 +1,2 @@\n import Mathlib.Data.Real.Basic\n+-- Proof change\n")
                prepare.dependencies(local, ["Tate"], low_memory=True)
                original = (repo / source).read_bytes()
                self.assertEqual(staged.read_bytes(), original + b"-- Proof change\n")
                self.assertEqual((local / source).read_bytes(), original)
                prepare.dependencies(local, ["Tate"], pristine=True)
                self.assertEqual(staged.read_bytes(), original)
                prepare.dependencies(local, ["Tate"], low_memory=True)
                prepare.dependencies(local, ["Tate"])
                self.assertEqual(staged.read_bytes(), original)
                (local / source).write_text("import Other\n")
                for mode in ({}, {"pristine": True}, {"low_memory": True}):
                    with self.assertRaisesRegex(SystemExit, "Modified or unpinned"):
                        prepare.dependencies(local, ["Tate"], **mode)

    def test_source_modes(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(prepare, "ROOT", Path(tmp)):
            base = Path(tmp) / "patches" / "OAI.T.patch"
            extra = base.parent / "low-memory" / base.name
            extra.parent.mkdir(parents=True)
            extra.touch()

            def select(low=False, pristine=False):
                return prepare.proof_patch("OAI.T", pristine=pristine, low_memory=low)

            self.assertIsNone(select())
            self.assertIsNone(select(pristine=True))
            self.assertEqual(select(low=True), extra)
            base.touch()
            self.assertIsNone(select(pristine=True))
            self.assertEqual(select(), base)
            with self.assertRaisesRegex(SystemExit, "Conflicting patches"):
                select(low=True)
            extra.unlink()
            self.assertEqual(select(low=True), base)

    def test_incompatible_source_modes(self):
        for name in ("prepare", "build"):
            r = run([sys.executable, str(prepare.ROOT / "scripts" / (name + ".py")),
                     "--pristine", "--low-memory"], capture_output=True, text=True)
            self.assertEqual(r.returncode, 2)
            self.assertIn("--pristine", r.stderr)
            self.assertIn("--low-memory", r.stderr)

    def test_proof_patch(self):
        with tempfile.TemporaryDirectory() as tmp:
            diff = Path(tmp) / "T.patch"
            diff.write_text("--- a/OAI/T.lean\n+++ b/OAI/T.lean\n@@ -1,2 +1,2 @@\n"
                            " import Mathlib.A\n-  rfl\n+  exact rfl\n")
            data = b"import Mathlib.A\n  rfl\n"
            self.assertEqual(prepare.patch_source(data, "OAI/T.lean", diff),
                             b"import Mathlib.A\n  exact rfl\n")
            diff.write_text(diff.read_text().replace("+  exact rfl", "+import Mathlib.B"))
            with self.assertRaisesRegex(SystemExit, "changed imports"):
                prepare.patch_source(data, "OAI/T.lean", diff)

    def test_staged_source(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(prepare, "ROOT", Path(tmp)):
            dest = Path(tmp) / ".deps/lean/OAI/T.lean"
            prepare.stage("OAI/T.lean", b"first")
            self.assertEqual(dest.read_bytes(), b"first")
            prepare.stage("OAI/T.lean", b"second")
            self.assertEqual(dest.read_bytes(), b"second")
            dest.rename(dest.with_suffix(".other"))
            dest.symlink_to(dest.with_suffix(".other"))
            with self.assertRaisesRegex(SystemExit, "Unexpected symlink"):
                prepare.stage("OAI/T.lean", b"third")

    def test_build_lock(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(prepare, "ROOT", Path(tmp)):
            with prepare.cache_lock():
                with self.assertRaisesRegex(SystemExit, "Another build"):
                    with prepare.cache_lock():
                        self.fail("nested build entered")

    def test_wrong_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            other = root / "lean" / "alternate"
            other.mkdir(parents=True)
            link = root / "OAI"
            link.symlink_to(other)
            with patch.object(prepare, "LINK", link):
                with self.assertRaisesRegex(SystemExit, "Invalid OAI link"):
                    prepare.linked_checkout()

    def test_worker_outlives_leader(self):
        proc = Mock(pid=1234)
        proc.poll.return_value = -signal.SIGTERM
        with patch.object(build.os, "killpg") as send, \
                patch.object(build.time, "monotonic", side_effect=[0, 1, 7]), \
                patch.object(build.time, "sleep"):
            build.stop_build(proc)
        self.assertEqual(send.call_args_list, [
            call(proc.pid, signal.SIGTERM), call(proc.pid, 0), call(proc.pid, signal.SIGKILL)])
        proc.wait.assert_called_once()

    def test_resource_checks(self):
        limits = SimpleNamespace(reserve_memory=4, reserve_disk=3, memory=8)
        for mem, disk, used in [(1, 10, 1), (10, 1, 1), (10, 10, 9)]:
            with patch.object(build, "available", return_value=(mem * build.GIB, disk * build.GIB)):
                with self.assertRaisesRegex(SystemExit, "Resource limit"):
                    build.check_limits(limits, used * build.GIB)

    def test_setup_cleanup(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(build, "BUILD", Path(tmp)):
            ir = Path(tmp) / "ir/OAI"
            out = Path(tmp) / "lib/lean/OAI"
            ir.mkdir(parents=True)
            out.mkdir(parents=True)
            for name in ["Done", "Running"]:
                (ir / f"{name}.setup.json").touch()
            (out / "Done.trace").touch()
            build.trim_setup()
            self.assertFalse((ir / "Done.setup.json").exists())
            self.assertTrue((ir / "Running.setup.json").exists())
            self.assertTrue((out / "Done.trace").exists())

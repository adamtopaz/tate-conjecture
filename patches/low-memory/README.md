# Checking with less memory

Both Python commands accept `--low-memory`. This option keeps the [ten patches for the staged build](../README.md) and adds the five changes below. Use it on both commands and keep each build in its own checkout. The option `--pristine` disables all patches. The options are mutually exclusive. The original OpenAI checkout is read-only in all modes.

## What changes

A conversion between two ways of describing the same cohomology space can dominate memory use when Lean unfolds the entire geometric construction. In four files we insert a typed local identity before specializing to the diagram in question. For example, `let view (x : A) : B := x; view y` exposes the equality of the two types at the general definition of the map. Substitution and function application recover `y`. This changes some statement expressions and two transparent bodies. The table lists the affected public expressions.

| File | Effect on the proof and public expressions |
| --- | --- |
| [Geo.Katz.Fiber](OAI.NumberTheory.Transcendence.Geo.Katz.Fiber.patch) | Prove compatibility for a general diagram before applying it to the fiber. Only private proof steps change. |
| [Deep.Relative.ChartModel](OAI.NumberTheory.Transcendence.Deep.Relative.ChartModel.patch) | Identify the source and target of a semilinear map before specialization. Rewrites the value of `wrapped` and the type of `toBundle_apply`. |
| [Deep.Absolute.UnitComparison](OAI.NumberTheory.Transcendence.Deep.Absolute.UnitComparison.patch) | Separate the symbol, truncation and compatibility of differential forms. Rewrites the value of `logClass` and the type of `sn_matches`. |
| [Deep.Frob.RelayEval](OAI.NumberTheory.Transcendence.Deep.Frob.RelayEval.patch) | View a de Rham class as a coefficient class in the types of `fromN_eq_open` and `Supplies.agrees`. |
| [Deep.Relative.Reflect](OAI.NumberTheory.Transcendence.Deep.Relative.Reflect.patch) | Use the same identification in `openClass_mapN` and `agrees`. A private lemma transports a period comparison between two diagrams. |

## Build and audit

These Linux commands illustrate a sampled 24 GiB budget with a separate memory reserve. Adjust the limits to actual headroom. The build samples anonymous resident memory and swap once per second. File-backed imports, other processes and short spikes also need room. Cache preparation is outside this budget.

```sh
python3 scripts/prepare.py --low-memory --cache Tate \
  ComparatorChallenges.TateDivisors.Challenge ComparatorChallenges.TateDivisors.Solution
python3 scripts/build.py --low-memory --trim-setup --jobs 1 --memory 24 --reserve-memory 6 \
  Tate ComparatorChallenges.TateDivisors.Challenge ComparatorChallenges.TateDivisors.Solution
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 scripts/AuditPatches.lean
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 scripts/AuditLowMemory.lean
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 scripts/Audit.lean
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 scripts/CheckStatements.lean
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 scripts/CheckKummer.lean
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 --run scripts/Replay.lean --audit-only
LEAN_NUM_THREADS=1 lake -f lakefile.staged.lean env lean -j1 --run scripts/Replay.lean --audit-only \
  ComparatorChallenges.TateDivisors.Solution TateDivisors.projective TateDivisors.quasiProjective
```

The [two holes in the challenge](../../ComparatorChallenges/README.md) are intentional. Only the solution declarations are audited in the last command. The body audit omits kernel replay. The memory needed for replay and the full Comparator runs is a separate question.

## Compare two trusted builds

In a second checkout at the same revision and toolchain, repeat **both Python commands** for the same three targets, omitting `--low-memory` from each. This keeps the reference OpenAI artifacts and the project artifacts in one directory. Set `REFERENCE` to its absolute `.lake/build/lib/lean` path. From the low-memory checkout, run

```bash
set -o pipefail
: "${REFERENCE:?Set REFERENCE to the staged reference lib/lean directory}"
find .deps/lean/OAI Tate Tate.lean ComparatorChallenges -name '*.lean' -print |
  sed -e 's@^\.deps/lean/@@' -e 's/\.lean$//' -e 's@/@.@g' |
  LC_ALL=C sort | xargs -n 200 lean -M3600 -j1 --run scripts/CheckInterfaces.lean "$REFERENCE" .lake/build/lib/lean
```

Use fresh source staging directories for this command. It compares all staged OpenAI files and all project modules. Batching bounds the number of module files read in any one process.

[`CheckInterfaces.lean`](../../scripts/CheckInterfaces.lean) compares public module imports, declaration names, kinds, safety, universe parameter lists, types and transparent definition bodies. It requires expression equality including binder names and annotations after at most 64 rounds of metadata erasure, beta reduction and let substitution. It never unfolds named constants. It omits theorem proofs, opaque bodies, private declarations, environment extensions and other compiler data. Use only trusted artifacts. The proof audits and [Comparator](../../ComparatorChallenges/README.md) have separate roles.

Run `python3 scripts/check_interface_examples.py` to exercise the comparison on tiny fixtures with the pinned Lean toolchain. The examples include a changed theorem statement, changed definition value, binder annotation, missing or extra declaration, changed imports, and a mathematically equal expression that still differs after the allowed reductions.

## Measurements with a populated dependency cache

Each of the five changed targets compiled individually under a 12 GiB sampled anonymous-memory budget with one build thread. The combined build completed with 8,655 jobs including cache hits. The audits of the thirteen declarations in [AuditLowMemory](../../scripts/AuditLowMemory.lean), the 135 project declarations, the 17 statement examples and the six Kummer checks passed. The 34 project results reached 239,160 declarations, and the two Comparator solution results reached 238,691. The only axioms found were `propext`, `Quot.sound` and `Classical.choice`.

Across 3,332 public module files, 145,444 types and 35,056 transparent definition bodies agreed with the ten-patch reference build. Six theorem types and two definition bodies required reduction, precisely those in the table. These measurements do not give an upper bound for a fresh build.

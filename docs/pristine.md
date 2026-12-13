# Verification with the original OpenAI sources

**The Tate theorems pass without the local patches.** The unmodified-source check starts with an empty OpenAI build directory, a pinned Lean toolchain and cached mathlib dependencies. The patches in this repository are optional ways to reduce the cost of type checking.

## What was checked

The proof at [8d6a0ed](https://github.com/adamtopaz/tate-conjecture/tree/8d6a0ed2e92e1db260debf03b592e4a89f28fb74) was built using the original 3,277 OpenAI source files. The 52 modules in `Tate/` and the root `Tate.lean` are unchanged at [02452a1](https://github.com/adamtopaz/tate-conjecture/tree/02452a11b98aa6bfdf3197941780858294773a43), where we also checked the Comparator modules, the Kummer examples and the comparison statements. See [the version table](checks.md#dependencies) for the pins.

| Check on unmodified upstream proofs | Result |
| --- | --- |
| `Tate` | Passed, 8,653 jobs including cache hits |
| `Tate` and both Comparator modules | Passed, 8,655 jobs including cache hits. The challenge has two intentional holes. |
| [Statement examples](../scripts/CheckStatements.lean) | All 17 passed |
| [Project axiom check](../scripts/Audit.lean) | All 135 selected declarations passed |
| [Kummer examples](../scripts/CheckKummer.lean) | All six passed |
| [Comparison check](../scripts/CheckComparison.lean) | All three passed |
| [Body audit](../scripts/Replay.lean) for 34 project roots | 239,125 declarations |
| Body audit for the two Comparator solution roots | 238,656 declarations |

Each of the last two traversals found exactly `propext`, `Quot.sound` and `Classical.choice`. An additional traversal of the three comparison checks reached 236,836 declarations. It found `Tate.Inputs.specialization` and the Galois pullback identification, with none of the 34 final Tate results or either Comparator proof. These counts concern the body audit. [Kernel replay](checks.md#rechecking-in-a-fresh-kernel) and [Comparator](../ComparatorChallenges/README.md) perform additional checks.

The build machine ran Lake offline against local copies of the pinned dependencies. The active build had its own unprivileged user and disabled networking. We transferred the results to a separate local build directory, verifying 3,330 source hashes and 49,950 artifact hashes. Lake accepted that cache for `Tate` with no recompilation. We reran the statement examples, project axiom check and body audit locally, with the same results.

The [public declaration check](../scripts/CheckInterfaces.lean) at [61ab662](https://github.com/adamtopaz/tate-conjecture/tree/61ab662eccd7602442210660aa84752a0f42e8d9) compared the 55 project and Comparator modules from this build and the default build. The 642 exported types and 94 transparent definition bodies agreed directly, with no reductions needed. This comparison excludes theorem proofs, opaque bodies, private declarations and extensions.

## Reproduce the source check

For the current default build use [the Lake instructions](audit.md). To reproduce this earlier build, use a separate checkout with the [optional configuration](../README.md#optional-memory-saving-workflow). On Linux, one possible sequence for a large host is

```sh
set -eu
set -- Tate ComparatorChallenges.TateDivisors.Challenge ComparatorChallenges.TateDivisors.Solution
python3 scripts/prepare.py --pristine --cache "$@"
python3 scripts/build.py --pristine --trim-setup --jobs 1 --memory 220 --reserve-memory 24 "$@"
export LEAN_NUM_THREADS=1
lake -f lakefile.staged.lean env lean -j1 scripts/Audit.lean
lake -f lakefile.staged.lean env lean -j1 scripts/CheckStatements.lean
lake -f lakefile.staged.lean env lean -j1 scripts/CheckKummer.lean
lake -f lakefile.staged.lean env lean -j1 -DautoImplicit=false scripts/CheckComparison.lean
lake -f lakefile.staged.lean env lean -j1 --run scripts/Replay.lean --audit-only
lake -f lakefile.staged.lean env lean -j1 --run scripts/Replay.lean --audit-only \
  ComparatorChallenges.TateDivisors.Solution TateDivisors.projective TateDivisors.quasiProjective
```

Pass `--pristine` at both preparation and build time. Adjust the limits to the machine. The sample uses a single worker to reduce overlap. Our actual build split the work into stages. The first parallel attempt recorded 180.44 GiB of proportional set size (PSS) in its primary monitor. We interrupted one expensive module, `PPProjective`, when it overlapped with `PPOmegaAction`. The other modules continued. Rebuilding `PPProjective` alone succeeded with a sampled peak of 114.65 GiB. The subsequent `Tate` build succeeded with a sampled peak of 69.52 GiB. The peaks describe individual runs. They are neither minimum requirements nor upper bounds. The local build script monitors anonymous resident memory and swap, so its budget is a different measurement.

## Identify the exact inputs

At the historical revisions listed above, after staging all three targets, the following fingerprint covers the relative paths and contents of the Lean sources, toolchain file, Lake configuration, challenge and solution files and both Comparator JSON files. It omits build outputs, package directories and scripts. The committed `lake-manifest.json` separately has SHA-256 `a0c6a2455748cb7de364c16716ff9744250ffb3c0692f203b924b32e34f38f0d`. Use a fresh source staging directory, since extra files also affect the digest.

```python
from hashlib import sha256
from pathlib import Path

files = [Path("lean-toolchain"), Path("lakefile.lean"), Path("Tate.lean"),
         *Path("Tate").rglob("*.lean"),
         *Path(".deps/lean/OAI").rglob("*.lean"),
         *Path("ComparatorChallenges/TateDivisors").glob("*")]
manifest = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p}\n" for p in sorted(files))
print(len(files), sha256(manifest.encode()).hexdigest())
```

All three modes have 3,336 files in the fingerprint at the revisions above that include Comparator. The [optional mode](../patches/low-memory/README.md) was added in 61ab662.

| Staging mode | SHA-256 of the sorted manifest |
| --- | --- |
| `--pristine` | `b4821bc6ef3c0596070a65b5bc6bc4aefa445515ac48a96a8fd658a1ec7ca1f4` |
| Default | `452f7fb78b1d3d28694a86bd43a14210458670b538b894a1e05592f314276308` |
| `--low-memory` | `7ae08bb1e8a7b4f1eb4898f83c8686adef5596861e696c5552b5e1a3b6bc17b4` |

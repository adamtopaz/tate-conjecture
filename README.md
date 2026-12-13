# The Tate conjecture for divisors

Work in progress on a Lean formalization. Our first target is the geometric form over a number field. For every prime ℓ and smooth projective variety X over K, the vectors with finite Galois orbit in H²ₑₜ(X_K̄, ℚℓ(1)) should be precisely the ℚℓ-span of first Chern classes of line bundles on X_K̄.

The proposed proof connects the comparison theorem in [OpenAI's math repository](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) to Lefschetz (1,1) and the Kummer class map. Passing to line bundles over K itself and extending the base field theorem are separate steps. See the [research notes](https://github.com/adamtopaz/global-tilting/tree/main/tate).

This is a research project. We will record theorem statements, build results and axiom checks with the proofs. The intended conclusion remains unverified until that audit is complete.

## Contributing

Track work in issues. Use topic branches and submit pull requests with a precise statement of what was checked, the commands used and any remaining hypotheses. Ask a second reader to review the exact revision before merging. Keep dependencies pinned and build outputs out of Git. Coordinate shared builds and check resource headroom before compiling dependencies.

## Results in this repository

* [`GaloisSpan`](Tate/GaloisSpan.lean) identifies finite orbits with the span of rational Hodge vectors given comparison.
* [`Twist`](Tate/Twist.lean) and [`Fiber`](Tate/Fiber.lean) specify the action on the geometric fiber and its relation to the cell model.
* [`Chern`](Tate/Chern.lean) compares the Kummer tower with the first Chern class on Betti cohomology.
* [`Descent`](Tate/Descent.lean) identifies the Galois-fixed part of the geometric line-bundle span with the ground-field span for a quasi-projective geometric fiber. It uses [finite orbits of maps](Tate/Orbits.lean), [invariant sections](Tate/Norm.lean) and [finite averaging](Tate/Averaging.lean).

## Reproduce a check

Use Python 3.10+ on Unix, Git and [elan](https://github.com/leanprover/elan). The Lean version is fixed in `lean-toolchain`. We use the same mathlib and transitive dependency revisions as the pinned OpenAI tree. The `OAI` link points at an unmodified checkout. Lake builds from verified copies under `.deps/lean`. A small set of [proof patches](patches/README.md) reduces the memory cost of checking upstream definitional equalities. Pass `--pristine` to both Python commands for the original proofs. Only imports reachable from the requested modules are built.

On Linux, from the repository root run

```sh
python3 scripts/prepare.py --cache
python3 scripts/build.py --trim-setup
LEAN_NUM_THREADS=1 lake env lean -j1 -M4096 scripts/Audit.lean
```

The first command prepares a sparse checkout in `.deps/math`, verifies source hashes and downloads the necessary mathlib cache. To reuse an existing checkout at the pinned commit, pass `--checkout /path/to/math` to `prepare.py`. Both commands accept a space-separated list of module names in place of the default `Tate`. The import scan is tailored to the pinned source and helps with cache selection. Lean checks the proofs.

The second command builds the specified modules using `lake build +Tate:olean` for the default target. It uses one low-priority CPU by default, checks for 4 GiB each of available memory and disk, and stops at 8 GiB of private process memory including swap. These are sampled limits. Check host and container headroom before using it. Set `--reserve-memory`, `--reserve-disk`, `--memory` (all GiB) and `--jobs` for the machine. The optional `--trim-setup` reclaims compiler setup JSON for completed OpenAI modules. Cache preparation is separate from the monitored build. Keep only one writer to a shared cache.

The last command checks the transitive axiom dependencies of the selected results against `propext`, `Classical.choice` and `Quot.sound`. Hypotheses in the theorem statements remain explicit. See the [patch audit](patches/README.md) for the three upstream proofs.

On a compatible non-Linux system, use the same preparation step and run `LEAN_NUM_THREADS=1 lake build +Tate:olean` with appropriate platform resource controls. No build or page publication runs automatically.

# Audit the Tate conjecture for divisors

Start with [Challenge.lean](TateDivisors/Challenge.lean). The two theorems at the bottom give the hypotheses. The definition `Assertions` immediately above them spells out the conclusions. No project module, Hodge comparison or complex embedding occurs in this file.

| Configuration | Theorems selected for comparison |
| --- | --- |
| [main.json](TateDivisors/main.json) | `TateDivisors.projective` and `TateDivisors.quasiProjective` |
| [projective.json](TateDivisors/projective.json) | `TateDivisors.projective` only |

Both compare the same two modules and permit only `propext`, `Quot.sound` and `Classical.choice`. There are no definition holes. The intentional `sorry` proofs in the challenge are local to that module. [Solution.lean](TateDivisors/Solution.lean) declares the same definitions and theorem names in a separate environment. It uses the projective proof directly for the first theorem. Both files compile separately. Never import them together.

## What is being asserted

Let `f : X ⟶ Sp k` be smooth and projective or quasi-projective. The field k has characteristic zero and is finitely generated over ℚ. L is an arbitrary algebraic closure of k, ℓ is any prime and Y is the base change to L. Fields and schemes are in Lean's small universe.

1. Compatible primitive roots of orders ℓⁿ exist in L. For **every** such choice the levelwise Kummer formula specifies a unique integral class map on geometric line bundles.
2. In H²(Y, ℚℓ(1)), the Galois-fixed subspace is spanned by classes pulled back from line bundles on X.
3. In H²(Y, ℚℓ(1)) and in H²(Y, ℤℓ(1)), the vectors with finite Galois orbit are precisely the spans of classes of line bundles on Y, over the respective coefficient rings. This includes integral torsion. Descent to line bundles on X in step 2 uses rational coefficients.

The formula in `conjugate` fixes the projection to X and acts by Spec(σ) on the projection to Spec L. Pullback on ordinary étale cohomology is multiplied by the cyclotomic character, giving the positive twist. The proof chooses a complex embedding internally. Changing the system of roots by a unit a of ℤℓ rescales all the classes by a⁻¹, preserving each span.

## Imported definitions to inspect

The challenge uses mathlib and the following parts of the [pinned OpenAI library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The challenge alone reaches 92 OpenAI source files. None of the local proof patches apply to them.

| In the challenge | Where to look |
| --- | --- |
| `IsProjective`, `IsQuasiProjective` | [Closed immersion or quasi-compact immersion into a finite projective space over the base](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Proj/Defs.lean#L72-L86) |
| `Line`, `lineMap` | [Locally free rank-one sheaves described by local frames](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Proj/Line.lean#L6-L38) and [pullback](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Proj/LineScheme.lean#L29-L51) |
| `KummerRoot`, `lower` | [Primitivity](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/ProjectiveLine/KummerRoot.lean#L23-L48) and [raising to the quotient of the orders](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/ProjectiveLine/KummerRoot.lean#L141-L157) |
| `frames`, `kummer` | The challenge chooses frames, forms their coboundary, then applies the negative [connecting map](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Topos/AbLES.lean#L24-L39) of the [Kummer sequence](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/ProjectiveLine/KummerCocycle.lean#L125-L172). |
| `Et.cohom` | [Small étale site with geometric points](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Et/Site.lean#L9-L37) and [derived sections of constant coefficients](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Et/Cohom.lean#L50-L68) |
| `Et.cohomZ`, `Et.cohomQ`, `Et.pullZ`, `Et.pullQ` | [Tower and pullbacks](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Et/Adic.lean#L594-L647), [inverse limit](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/ATower.lean#L89-L99) and [extension of scalars](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/ATower/Rat.lean#L22-L31) |

For the solution's identification of the formula, see the upstream [frame class](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Chern.lean#L216-L226) and its [cocycle proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Frame.lean#L136-L144), [definition of the étale first Chern class](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Etale.lean#L93-L107) and [change of roots formula](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Etale.lean#L142-L152). These references are on the proof side only.

## Run Comparator on Linux

The format follows the [OpenAI examples](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges). Use Git, Python 3.10+, elan, Go 1.26+, a Linux kernel with Landlock and a working systemd user session for the command below. Start at the project root. Build the tools outside the project with the project's Lean toolchain.

```sh
set -eu
tools=$(mktemp -d)
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
git clone https://github.com/leanprover/comparator.git "$tools/comparator"
git -C "$tools/comparator" checkout --detach d03acab154d269c06e60e4de7e4cc85deebff94b
(
  cd "$tools/comparator"
  lake build comparator lean4export:exe
  test "$(git -C .lake/packages/lean4export rev-parse HEAD)" = 076e8e57707e813375e8f9da8bf989799ace9680
)
git clone https://github.com/Zouuup/landrun.git "$tools/landrun"
git -C "$tools/landrun" checkout --detach 573aa723afb16bb1da2dbe24fc00df46cd0ad13b
mkdir "$tools/bin"
(cd "$tools/landrun" && CGO_ENABLED=0 go build -trimpath -o "$tools/bin/landrun" ./cmd/landrun)
export PATH="$tools/bin:$tools/comparator/.lake/build/bin:$tools/comparator/.lake/packages/lean4export/.lake/build/bin:$PATH"
```

If you [checked out the original sources directly](../docs/audit.md#get-the-original-sources), skip the next block. Otherwise, prepare the pinned sources and mathlib cache. For just the statement, specify only the challenge module in the preparation command and stop after building it. To use completely unmodified upstream proofs, add `--pristine` to the preparation command. That option needs substantially more memory. See [build notes](../README.md#reproduce-a-check).

```sh
python3 scripts/prepare.py --cache \
  ComparatorChallenges.TateDivisors.Challenge ComparatorChallenges.TateDivisors.Solution
lake build ComparatorChallenges.TateDivisors.Challenge
```

Use a **fresh, unprivileged environment** with trusted challenge sources, tools, dependencies, Lake configuration and caches. Review [Comparator's trust assumptions](https://github.com/leanprover/comparator/blob/d03acab154d269c06e60e4de7e4cc85deebff94b/README.md). For an adversarial check, never compile the proposed solution there before running Comparator. Use a separate machine or container without secrets and with sufficient memory and disk. The Python build monitor does not limit Comparator's child jobs. In particular, bound parallelism at the host level when rebuilding dependencies. Use the additional socket restriction recommended by Comparator.

```sh
systemd-run --user --wait --pipe --property=RestrictAddressFamilies=~AF_UNIX \
  -E PATH="$PATH" --working-directory="$PWD" -- \
  lake env comparator ComparatorChallenges/TateDivisors/main.json
```

Substitute `projective.json` to check only the projective theorem. Comparator builds the two modules, compares their statements and referenced definitions, checks the allowed axioms and replays the solution in Lean's kernel. Require a zero exit status and `Your solution is okay!`. Neither configuration enables an external kernel.

For a development check in a trusted workspace with the solution already built, inspect its proof dependencies directly with

```sh
lake env lean --run scripts/Replay.lean --audit-only \
  ComparatorChallenges.TateDivisors.Solution \
  TateDivisors.projective TateDivisors.quasiProjective
```

This last command only checks the dependency closure and axiom list. It does not compare the two statements or run kernel replay.

## Test the mathematical conventions

The optional [Kummer checks](../scripts/CheckKummer.lean) import the solution module. After building that module, run

```sh
lake env lean -DautoImplicit=false scripts/CheckKummer.lean
```

The first four checks are independent of the Tate theorem. They identify the kernel of the level-N class map with Nth powers of line bundles up to isomorphism, check the positive cyclotomic twist at finite level and compute that H² of the geometric projective line with twist (1) is free of rank one with trivial Galois action over ℚℓ and ℤℓ.

The last two use the projective solution. Some ground-field bundle has nonzero geometric Kummer class at some level. For each ℓ there is a single geometric line bundle whose class has additive order exactly ℓⁿ at every level n, for every choice of primitive root. This tests the integral span as well as the rational fixed space. The script checks the allowed axioms of all six results.

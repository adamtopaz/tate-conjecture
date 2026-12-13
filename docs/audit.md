# Audit the proof with Git and Lake

You can check this project against an unchanged Git checkout of OpenAI’s work. This route needs no Python preparation, generated Lean source or local proof patches.

## Read the statement first

Start with [the two theorem signatures](../ComparatorChallenges/TateDivisors/Challenge.lean#L89-L99) and [`Assertions`](../ComparatorChallenges/TateDivisors/Challenge.lean#L69-L87). Check the ground field, the quantification over algebraic closures and primes, the positive cyclotomic twist, and the distinction between ground-field and geometric line bundles. The challenge has two intentional `sorry` proofs and imports no `Tate` modules. The [definition index](../ComparatorChallenges/README.md#imported-definitions-to-inspect) links to the relevant upstream files. The [solution](../ComparatorChallenges/TateDivisors/Solution.lean) lives in a separate module.

## Get the original sources

Use a **fresh** checkout of the Tate project on Linux with [elan](https://github.com/leanprover/elan) and Git. Record the Tate revision being reviewed. Inspect the short [Lake file](../lakefile.lean) and [manifest](../lake-manifest.json) before running Lake. Use a clean, unprivileged environment and trusted dependencies.

Lake obtains `OAI` from the `lean` subdirectory of [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) at the commit below. Keep the committed manifest in place. **Do not run `lake update` or `lake --update` for this audit.** [OpenAI’s Lake configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean#L268-L323) runs Git commands and applies compatibility patches to other dependencies. The OpenAI Lean files used in the proof stay unchanged.

The manifest lists 60 packages. On first use, the upstream configuration also prepares 11 compatibility checkouts under `.lake/packages/OAI/lean/.lake/packages`. The [post-update check](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean#L323-L335) expects those nested directories for packages such as `iut`. As a dependency of this project, Lake resolves `iut` at `.lake/packages/iut`. Updating the manifest can therefore fail the upstream directory check. The ordinary build with the existing manifest avoids the post-update step.

```sh
set -eu
git rev-parse HEAD
export LEAN_NUM_THREADS=1
lake exe cache get  # optional, if using the mathlib cache
lake build +ComparatorChallenges.TateDivisors.Challenge:olean
pin=0a7d702ba75db81ba09de7600adeefcd637588c1
test "$(git -C .lake/packages/OAI rev-parse HEAD)" = "$pin"
git -C .lake/packages/OAI diff --exit-code HEAD -- lean/OAI
```

## Check only the challenge

Stop after the commands above to check just the question. They compile 92 OpenAI modules. Expect two warnings for the placeholders. The package checkout and mathlib cache can require substantial disk space.

## Compare the solution with the challenge

For independent review, run [the pinned Comparator tools](../ComparatorChallenges/README.md#run-comparator-on-linux) on `main.json` **before building the solution**. Use the tool installation and isolation instructions there. The two files make the same declarations in separate environments. Never import both together.

This is a large check. One original upstream module reached [114.65 GiB PSS](pristine.md#reproduce-the-source-check) in a build here. Thread limits do not bound memory. Use host resource controls. The [verification record](checks.md) describes the runs performed.

## Check the solution directly in a trusted workspace

For a development check, you can also run the following after source setup. This uses Lean alone to inspect the solution and its axioms. Comparator additionally compares the statement and referenced definitions against the challenge.

```sh
export LEAN_NUM_THREADS=1
lake build +ComparatorChallenges.TateDivisors.Solution:olean
lake env lean -j1 --stdin <<'LEAN'
import ComparatorChallenges.TateDivisors.Solution
#print axioms TateDivisors.projective
#print axioms TateDivisors.quasiProjective
LEAN
git -C .lake/packages/OAI status --porcelain -- lean/OAI
```

Each theorem should report exactly `propext`, `Classical.choice` and `Quot.sound`. The final command should print nothing. To inspect where the hard theorems enter, see the [compiled proof trace](inputs.md#tracing-the-inputs) and the [application of OpenAI’s original declarations](inputs.md#applying-the-original-openai-declarations).

## Test of these instructions

With the pinned packages fetched in advance, we checked all 60 Git revisions and built the challenge through the ordinary Lake package. We also compiled the solution with `lake env lean` using previously verified Tate and unmodified OpenAI artifacts. Both axiom lists matched. The [body audit](checks.md) of the two solutions reached 238,656 declarations and only the three standard axioms. This test reused compiled dependencies.

For the earlier check at [ffb406c](https://github.com/adamtopaz/tate-conjecture/tree/ffb406cdb762bff70fd830aff976f6fc55ad85d1#audit-the-proof) we checked out the same OpenAI sources directly under `.deps`. We built the challenge with its 92 dependencies, then reused the remaining [verified original OpenAI artifacts](pristine.md#what-was-checked) and rebuilt all 48 required Tate modules and the solution. The OpenAI checkout stayed clean. That revision also provides a smaller checkout if fetching the full package graph is impractical.

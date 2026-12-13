# Audit the proof with Git and Lake

You can check this project against an unchanged Git checkout of OpenAI’s work. This route needs no Python preparation, generated Lean source or local proof patches.

## Read the statement first

Start with [the two theorem signatures](../ComparatorChallenges/TateDivisors/Challenge.lean#L89-L99) and [`Assertions`](../ComparatorChallenges/TateDivisors/Challenge.lean#L69-L87). Check the ground field, the quantification over algebraic closures and primes, the positive cyclotomic twist, and the distinction between ground-field and geometric line bundles. The challenge has two intentional `sorry` proofs and imports no `Tate` modules. The [definition index](../ComparatorChallenges/README.md#imported-definitions-to-inspect) links to the relevant upstream files. The [solution](../ComparatorChallenges/TateDivisors/Solution.lean) lives in a separate module.

## Get the original sources

Use a **fresh** checkout of the Tate project on Linux with [elan](https://github.com/leanprover/elan) and a Git version supporting `clone --revision` (tested with Git 2.54). Record the Tate revision being reviewed. Read the short [Lake file](../lakefile.lean) and [manifest](../lake-manifest.json) before running Lake. Use a clean, unprivileged environment and trusted dependencies.

```sh
set -eu
git rev-parse HEAD
pin=0a7d702ba75db81ba09de7600adeefcd637588c1
git clone --revision="$pin" --depth=1 --filter=blob:none --no-checkout \
  https://github.com/openai/math.git .deps
git -C .deps sparse-checkout set --cone \
  lean/OAI/NumberTheory/Transcendence lean/OAI/NumberTheory/Approximation
git -C .deps checkout --detach "$pin"
test "$(git -C .deps rev-parse HEAD)" = "$pin"
git -C .deps diff --exit-code HEAD -- lean/OAI
```

[Lake](../lakefile.lean#L6-L9) takes mathlib from Git and reads `lean_lib OAI` directly from `.deps/lean`. In this checkout `.deps/lean` is the `lean/` directory of the **original OpenAI Git checkout**. You can examine every imported file there. Keep this checkout separate from the memory-saving workflow, whose preparation script writes to that same location.

Why is OpenAI absent from `lake-manifest.json`? The [upstream Lake package](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean#L11-L100) declares 35 direct dependencies and [prepares compatibility patches](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean#L268-L323) for other projects. The imports needed here use mathlib and its dependencies. Configuring the source directory locally keeps those other packages and hooks out of this build. The OpenAI revision is pinned above and in [the preparation script](../scripts/prepare.py#L15-L19) for the alternative workflow. A bare clone of the Tate project needs one of these source setup steps.

## Check only the challenge

The statement reaches 92 OpenAI files. The optional `lake exe cache get` fetches the mathlib cache, which can require substantial disk space. Omit it to compile those dependencies from source or if the dependencies are already built.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build +ComparatorChallenges.TateDivisors.Challenge:olean
```

Expect two warnings for the placeholders. This checks only that the question makes sense to Lean.

## Compare the solution with the challenge

For independent review, run [the pinned Comparator tools](../ComparatorChallenges/README.md#run-comparator-on-linux) on `main.json` **before building the solution**. Use the tool installation and isolation instructions there. Skip the Python preparation step, since Git has already supplied the sources. The two files make the same declarations in separate environments. Never import both together.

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
git -C .deps status --porcelain
```

Each theorem should report exactly `propext`, `Classical.choice` and `Quot.sound`. The final command should print nothing. The [input table](inputs.md) explains which upstream theorems enter the argument.

## Test of these instructions

At [c43baa2](https://github.com/adamtopaz/tate-conjecture/tree/c43baa2376227778d00c45a0ae59fdc889823e0c), with the pinned mathlib dependencies cached, we used the Git commands above and an empty project build directory. The challenge compiled all 92 of its OpenAI dependencies and gave the two expected warnings. For the solution, we reused the remaining [verified original OpenAI artifacts](pristine.md#what-was-checked). Lake compiled the 48 required Tate modules and the solution. Both axiom lists matched and the OpenAI checkout stayed clean. This test checked the direct Lean route. See [the verification record](checks.md) for separate checks.

# What was checked

**The proof also passes with [all 3,277 upstream sources unmodified](pristine.md).** The table here records the first completed build with the default memory-saving patches. The [optional smaller build](../patches/low-memory/README.md) and the unmodified build have different proof terms, so their dependency counts differ.

The reference revision [8d6a0ed](https://github.com/adamtopaz/tate-conjecture/commit/8d6a0ed2e92e1db260debf03b592e4a89f28fb74) contains 52 project modules. The [final theorems](../Tate/Divisors.lean) and [equivariant maps](../Tate/Fixed.lean) quantify over fields in Lean's small universe, any prime, any algebraic closure and, where needed for coordinates, any embedding of that closure into ℂ. The hypotheses on the scheme and field are visible in the declarations. `exists_complex_embedding` proves the embedding type is inhabited. No comparison, specialization, Picard or Hodge theorem is left as an assumption on the user.

## Dependencies

| Component | Revision |
| --- | --- |
| Lean | [4.34.1](https://github.com/leanprover/lean4/tree/v4.34.1) |
| mathlib | [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) |
| OpenAI | [0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) |

The preparation step checked 3,277 OpenAI files against Git blobs. The first completed run used the [ten reviewed changes](../patches/README.md) to the staged build tree. They reduce conversion costs. In two auxiliary statements in `PPOmegaAction`, a transparent abbreviation makes the identification of two presentations explicit. The full comparison inputs are supplied by checked terms. See [the input table](inputs.md).

## Checks on the resulting theorems

| Check | Result at the reference revision |
| --- | --- |
| `lake build +Tate:olean` | Passed, 8,653 jobs in the target graph, including cache hits |
| [CheckStatements](../scripts/CheckStatements.lean) | 17 client examples accepted by Lean |
| [Audit](../scripts/Audit.lean) | 135 declarations, only the three standard axioms |
| [Replay](../scripts/Replay.lean) with `--audit-only` | 34 targets, 239,145 reachable declarations, only the same three axioms |

The set of axioms in the inspected graph is exactly `propext`, `Quot.sound` and `Classical.choice`. A reference to `sorryAx` or an additional axiom fails the check. The raw traversal checks types, theorem proofs, definitions, opaque bodies and mutual inductives. It rejects missing declarations and unsafe or partial dependencies. Its roots are all 14 public theorems of `Tate.Divisors` and all 20 public definitions and theorems of `Tate.Fixed`.

The expanded examples are useful because even a proof with only standard axioms can have an unproved comparison as a parameter, or refer to the wrong action. They expose the pullback, cyclotomic character, Kummer class at each level, spans and ground-field pullback. The finite-extension examples test the formulation with a finite-dimensional intermediate field. The fixed-space examples instantiate the isomorphisms. The corresponding `fixedQ_apply` and `fixedZ_apply` theorems identify the maps with the actual cycle classes.

## Rechecking in a fresh kernel

After [building the project](../README.md#reproduce-a-check), run

```sh
lake env lean --run scripts/Replay.lean
```

This mode first performs the same body traversal. It then submits the dependency graph to [Lean's replay procedure](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/Replay.lean) in an empty kernel environment and checks that all requested roots are present afterwards. A successful full run ends with `Kernel replay complete`. This uses the same Lean kernel. The `--audit-only` mode stops before this step. To check a smaller selection, supply a module and at least one declaration name.

```sh
lake env lean --run scripts/Replay.lean Tate.Divisors Tate.FieldBase.geometric
```

The mathematical interpretation of the definitions remains a separate question. The source of the Néron–Severi map uses [algebraic equivalence in connected families](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/NeronSeveri.lean#L28-L44). Its target uses the [étale tower](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Et/Adic.lean#L594-L613) with the [cyclotomic twist](../Tate/FieldAction.lean). The [Kummer class](../Tate/FieldChern.lean) is given by the negative connecting homomorphism on the frame cocycle in the library's convention. It agrees with the Betti class under comparison.

The results concern characteristic zero. The integral statement on invariants uses geometric divisor classes. The proof of descent to line bundles over the ground field requires rational coefficients.

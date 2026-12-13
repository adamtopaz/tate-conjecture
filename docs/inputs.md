# Upstream proofs for the projective and open cases

See [the comparison statement and attribution](comparison.md) for the distinction between the scope of OpenAI’s paper and the stronger Lean input, including a checked application to arbitrary smooth projective cohomology.

[FieldTate.lean](../Tate/FieldTate.lean) proves the implications from one specialization theorem and eight geometric inputs. All nine have Lean proof declarations with closed statements in [the pinned OpenAI tree](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). Each declaration below has the prefix `OAI.NumberTheory.Transcendence.`.

| Input | Proof at the pin | Role |
| --- | --- | --- |
| Specialization | [`MumfordTate.Spec.Specialization.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L1427-L1432) | Places the Mumford–Tate group inside connected ℓ-adic monodromy at each embedding and provides the realization. |
| ArchTateTheory | [`MumfordTate.ArchTateTheory.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L1244-L1249) | Identifies the Hodge action on the dual of H² of the projective line. |
| EtTate | [`MumfordTate.EtTate.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ComparisonAndExponentials.lean#L450-L453) | Gives the positive cyclotomic character on that dual. |
| HodgeComparison | [`Geo.HodgeComparison.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L881-L885) | Relates the Hodge filtration to the analytic filtration in Lefschetz (1,1). |
| ArtinKit | [`ArtinKit.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L703-L709) | Compares Betti and étale cohomology and their pullbacks. |
| AnRegular | [`Betti.AnRegular.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L396-L399) | Provides Betti regularity used by the analytic and Chern comparisons. |
| ChernLaws | [`PeriodRelations.Picard.ChernLaws.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Proofs/ChernClasses.lean#L15-L18) | Supplies the laws of the integral Betti first Chern class. |
| Connectivity | [`Analytic.Connectivity.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricComparisons.lean#L18-L20) | Provides the analytic connectivity results used by the Picard proof. |
| Algebraization | [`PeriodRelations.Picard.Algebraization.holds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Proofs/PicardAlgebraization.lean#L23-L28) | Supplies algebraic line bundles in the integral Lefschetz argument. |

The integral [Lefschetz (1,1) theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Kernel.lean#L652-L658) and [finite-level comparison of Chern classes](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Etale.lean#L489-L497) are upstream theorems using these inputs. [Lefschetz](../Tate/Lefschetz.lean) and [FieldChern](../Tate/FieldChern.lean) pass to rational Betti classes and the compatible ℓ-adic classes.

The [number-field proof](../Tate/NumberField.lean) can obtain its two period-system inputs from [TheoremG.assembled](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L551-L556) via `.applicability` and `.comparison` at `comparisonPP`. The proof for finitely generated fields instead uses specialization directly on smooth projective cohomology. It needs only the group inclusion at the chosen embedding. The stronger equality at very general embeddings plays no role.

## Inputs for smooth quasi-projective schemes

[Boundary.lean](../Tate/Boundary.lean) uses **13** named inputs. It strengthens `Geo.HodgeComparison` to `Geo.Mixed`, which extends it, and adds four more geometric inputs. All five declarations below are in the same `Proofs.GeometricPeriodFields` module already needed for the projective proof.

| Proof at the pin | Role |
| --- | --- |
| [`Resolution.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L462-L464) | Choose a smooth projective compactification and resolve the boundary. |
| [`Betti.Poincare.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L843-L848) | Use perfect pairings and invariance of the image under proper modification. |
| [`Cell.KunB.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L850-L853) | Use the Betti Künneth formula to prove how the gauge action scales the duality pairing. |
| [`Cube.BettiPair.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L855-L859) | Compute the relative groups by a closed cube and identify the ambient map. |
| [`Geo.Mixed.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L887-L891) | Supply pure weights on the projective strata and the underlying Hodge comparison. |

The [boundary argument](open.md) only invokes specialization for smooth projective cohomology. The mixed cohomology of the open scheme itself need not satisfy a specialization theorem.

## Divisor groups and integral coefficients

The number of named inputs depends on whether the conclusion identifies the image of the cycle map or also identifies its source. The counts are the same for ℤℓ and ℚℓ coefficients.

| Geometric conclusion | Smooth projective | Smooth quasi-projective |
| --- | --- | --- |
| Finite-orbit classes equal the span of geometric Chern classes | 9 | 13 |
| The cycle map is an isomorphism onto the finite-orbit classes | 10 using NS | 14 using PicQ |

The extra input [`PeriodRelations.Picard.Kernels.holds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Proofs/HilbertFunctions.lean#L58-L68) identifies the kernel of the integral Betti Chern class with the maximal divisible subgroup of Pic. For smooth projective schemes this subgroup consists of the algebraically trivial classes. [Neron](../Tate/Neron.lean) and [IntegralNeron](../Tate/IntegralNeron.lean) use this identification to prove injectivity after scalar extension.

The [saturation argument](../Tate/ChernSaturation.lean) uses [`PeriodRelations.Picard.c1_division`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Hilbert90.lean#L583-L614). If a line bundle has integral Betti class $n x$ for a positive integer $n$, this theorem produces an $n$-th root with class exactly $x$, including its torsion component. Its comparison hypotheses follow from `ArtinKit`, `Betti.AnRegular` and `ChernLaws`, already among the nine inputs. See [the integral proof](integral.md).

## Verification standard

[Geometry](../Tate/Geometry.lean) supplies the assembled geometric results, including the Picard kernel theorem. [Specialization](../Tate/Specialization.lean) specializes the upstream assembly steps to the needed inputs. In particular, `Tate.Inputs.theoremG` and `Tate.Inputs.specialization` reproduce the relevant upstream proof terms under local names. This avoids importing unrelated comparisons from the full upstream aggregate.

[Divisors](../Tate/Divisors.lean) applies the reductions using these terms and local instances. [Fixed](../Tate/Fixed.lean) adds the equivariant and finite-extension formulations. The [verification record](checks.md) distinguishes checks of the resulting types, their axiom dependencies and the declaration bodies. See also the [reviewed upstream proof changes](../patches/README.md).

## Mathematical scope

The input field is finitely generated over ℚ. An algebraic closure is given as an algebraic, algebraically closed extension. The embedding of the closure into ℂ provides compatible roots of unity for Kummer coordinates. `FieldBase.exists_complex_embedding` supplies existence. The action itself is intrinsic and the result quantifies over every such embedding.

Every nonzero integer is invertible in ℚℓ. This matters when clearing denominators in Lefschetz (1,1) and when descending a norm of a line bundle. Over ℤℓ the fixed-class theorem uses the invariants of the geometric Néron–Severi module. The conclusion about classes of line bundles defined over the ground field uses ℚℓ. All the Tate conclusions here concern characteristic zero.

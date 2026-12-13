# Upstream proofs for the projective and open cases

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

The [number-field proof](../Tate/NumberField.lean) can obtain its two period-system inputs from [TheoremG.assembled](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L551-L556) via `.applicability` and `.comparison` at `comparisonPP`. The proof for finitely generated fields instead uses specialization directly on smooth projective cohomology. It needs only the group inclusion at the chosen embedding. The stronger equality at very general embeddings plays no role.

## Inputs for smooth quasi-projective schemes

[Boundary.lean](../Tate/Boundary.lean) uses **13** named inputs. It strengthens `Geo.HodgeComparison` to `Geo.Mixed`, which extends it, and adds four more geometric inputs. All five declarations below are in the same `Proofs.GeometricPeriodFields` module already needed for the projective proof.

| Proof at the pin | Role |
| --- | --- |
| [`Resolution.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L462-L464) | Choose a smooth projective compactification and resolve the boundary. |
| [`Betti.Poincare.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L843-L848) | Use perfect pairings and invariance of the image under proper modification. |
| [`Cell.KunB.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L850-L853) | Apply the pairing identity for the cohomology action. |
| [`Cube.BettiPair.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L855-L859) | Compute the relative groups by a closed cube and identify the ambient map. |
| [`Geo.Mixed.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean#L887-L891) | Supply pure weights on the projective strata and the underlying Hodge comparison. |

The [boundary argument](open.md) only invokes specialization for smooth projective cohomology. The mixed cohomology of the open scheme itself need not satisfy a specialization theorem.

## Verification standard

Finding a declaration in source establishes where the proof is written. The current [axiom audit](../scripts/Audit.lean) checks the implications with their stated inputs. A conditional theorem can have only standard axioms even when its strongest input is still open.

[Issue 33](https://github.com/adamtopaz/tate-conjecture/issues/33) tracks the remaining work. We must instantiate each argument with a checked proof term, inspect the resulting theorem types, and audit both conclusions after importing the compiled module into a fresh Lean process. Any axiom outside `propext`, `Classical.choice`, and `Quot.sound` fails the check. [Build patches](../patches/README.md) must also be reviewed. A proof assembled directly from the component lemmas may have a smaller import closure than the named upstream wrapper.

## Mathematical scope

The input field is finitely generated over ℚ. An algebraic closure is given as an algebraic, algebraically closed extension. The embedding of the closure into ℂ provides compatible roots of unity for Kummer coordinates. `FieldBase.exists_embedding` supplies existence from specialization. The action itself is intrinsic and the result quantifies over every such embedding.

Every nonzero integer is invertible in ℚℓ. This matters when clearing denominators in Lefschetz (1,1) and when descending a norm of a line bundle. The conclusion concerns the rational span of first Chern classes. Integral Tate, injectivity of a separately defined Néron–Severi realization, and fields of positive characteristic lie outside these statements.

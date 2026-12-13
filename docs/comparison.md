# Which Mumford–Tate theorem does the proof use?

The hard input comes from [OpenAI’s Lean library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) at `0a7d702`. For the rational projective proof, **the inclusion of Mumford–Tate in connected monodromy on the twisted degree-two system at the chosen embedding suffices**. The [open case](open.md) also uses semisimplicity on smooth projective cohomology and the inclusion for the projective boundary strata.

## The paper and the Lean library

The [abstract](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L70-L77) of *The Mumford–Tate conjecture for abelian varieties* and [Corollary 9.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L1525-L1532) concern abelian varieties and 1-motives. The paper [explains the invariant-space deduction for powers of abelian varieties](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L1279-L1290). That result alone would leave the case of an arbitrary smooth projective scheme open in this argument.

The stronger scope is visible directly in the Lean sources. Follow these links in order.

1. [`Primitive` and `Generated`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Statement.lean#L16-L22) start with an arbitrary smooth projective scheme over the field and an integer degree. A frame puts cohomology and the comparison maps in coordinates. The associated system, called a *lens*, records the Hodge action and the étale actions at all primes.
2. [`Specialization.assertions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Statement.lean#L110-L138) applies to every finitely generated field of characteristic zero. Its `valid` field gives `Valid.contained` for every generated system at every embedding. Its `compared` field gives equality for all generated systems simultaneously at [very general embeddings](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Statement.lean#L65-L78). [`Contained` and `Compared`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Lens.lean#L46-L57) specify the direction and quantify over all primes.
3. [`Specialization.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L1427-L1432) supplies the proof in OpenAI’s source. The following [`Claim.Theorem.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L1434-L1439) packages a [formulation for finite sums](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Claim.lean#L42-L69). The Tate proof uses the generated systems directly. [`Tate.Inputs.specialization`](../Tate/Specialization.lean#L185-L199) assembles the necessary upstream proof steps locally so that unrelated parts of the aggregate file need not be built. A [separate check](inputs.md#applying-the-original-openai-declarations) applies OpenAI’s original `Specialization.assembled` to the divisor reductions directly.
4. For number fields OpenAI also supplies [`NFBase.assembled`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L1377-L1381), whose [`compared` field](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/NFBase.lean#L10-L12) gives [`AllCompared`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Field.lean#L121-L124) at every embedding.

[OpenAI’s Comparator notes](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L24) explicitly exclude the Mumford–Tate conjecture for abelian varieties from the challenge statements. Our [Comparator challenge](../ComparatorChallenges/TateDivisors/Challenge.lean) states the divisor conclusions directly.

## Inspect the groups on cohomology

After building `Tate`, run

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 -DautoImplicit=false scripts/CheckComparison.lean
```

[`CheckComparison`](../scripts/CheckComparison.lean) applies the same upstream specialization proof without using the final Tate results. It expands the conclusion for a single smooth projective scheme in **any** cohomological degree. Fix a complex embedding $s$ of the ground field $k$, an algebraic closure $L/k$, any extension $t$ of $s$ to $L$, and a prime $\ell$. The statement includes existence of frames and of such an extension. In a rational Betti frame and the corresponding étale basis, the two groups lie in the same $\mathrm{GL}_n(\mathbf C)$.

* $H$ is the [smallest Zariski-closed subgroup defined over $\mathbf Q$ containing the Hodge torus action](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Defs.lean#L134-L149).
* $G$ is the [identity component of the Zariski closure](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Groups/Group/Defs.lean#L28-L40) of the full Galois image. The representation is continuous over $\mathbf Q_\ell$. Its matrices are those of the usual pullbacks on étale cohomology of the geometric fiber, in the basis obtained by [Artin comparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Statement.lean#L42-L56). We view the matrices over $\mathbf C$ using the library’s [fixed field embedding](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Local/StdEmb.lean#L68-L69), with no continuity assertion for this change of scalars.

The check identifies the range of the étale matrices in the system with the range of this Galois representation using surjectivity of restriction. [`singleETX_galois`](../Tate/FieldAction.lean#L96-L109) identifies pullback on the single cell with pullback on the scheme.

| Lean theorem | Statement in these coordinates |
| --- | --- |
| `atEveryEmbedding` | $H\subseteq G$ for every $s$. |
| `atVeryGeneralEmbeddings` | $H=G$ outside a countable union of proper hypersurfaces in transcendence-basis coordinates. |
| `overNumberFields` | $H=G$ for every $s$ when $k$ is a number field. |

The last step follows because all embeddings of a number field have the same empty tuple of transcendence-basis coordinates. The check uses the existence of an embedding avoiding the exceptional set. In `Comparison s equality`, the flag controls the extra conjunct `equality → H = G`. The inclusion is unconditional in both cases. The checks concern the pinned definitions of the groups, cohomology and comparison maps. Their mathematical interpretation remains open to independent review.

## The steps specific to the divisor proof

On $H^2(1)$ the connected monodromy group fixes every vector with finite Galois orbit. The stabilizer of a vector is Zariski closed, and the orbit is a finite set. Thus $H\subseteq G$ puts the vector in the $H$-fixed subspace. We need rational **generators** for this space. A particular $\ell$-adic vector need not be rational.

| OpenAI’s library supplies | This repository proves |
| --- | --- |
| The Hodge and étale actions on the Tate line and the specialization theorem above | [The twist belongs to the generated systems](../Tate/Generated.lean#L86-L126) and [its action is the cyclotomic twist of ordinary pullback](../Tate/FieldAction.lean#L127-L157). |
| [Invariant vectors span the fixed subspace over $\mathbf C$](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Groups/RSys/Invariants.lean#L208-L222) | [Descent of the span to $\mathbf Q_\ell$](../Tate/InvariantSpan.lean) and [application to finite Galois orbits](../Tate/FieldHodge.lean#L55-L84). |
| [Integral Lefschetz (1,1)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Kernel.lean#L652-L658) and [finite-coefficient Chern comparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Etale.lean#L489-L497) | [Clearing denominators](../Tate/Lefschetz.lean#L85-L138) and [comparison through the Kummer tower](../Tate/FieldChern.lean) for an arbitrary algebraic closure. |
| [Resolution, duality, weights and Picard results](inputs.md) | [Norm descent](../Tate/FieldDescent.lean), [the boundary argument](open.md), [saturation and the divisor cycle isomorphisms](integral.md). |

The projective implication is recorded, for example, in [Moonen, introduction](https://www.math.ru.nl/~bmoonen/Papers/TMTCC1.pdf#page=1). For the relation between the projective and open statements see [Kahn, Proposition 5(b)](https://webusers.imj-prg.fr/~bruno.kahn/preprints/Tate-pour-les-diviseurs-ENT.pdf#page=6). The local proof treats the boundary by controlling fixed vectors in stable quotients, then uses semisimplicity on the compactification to choose a finite-orbit lift. The source map records which arguments were formalized here. It makes no claim of historical priority.

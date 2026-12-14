import VersoManual

open Verso.Genre Manual

#doc (Manual) "Tate for divisors" =>

%%%
shortTitle := "Tate for divisors"
%%%

Start with a smooth projective variety over a number field and a line bundle on its geometric fiber.
The first Chern class of that bundle has only finitely many Galois conjugates.
The Tate conjecture for divisors asks for a converse.
If a cohomology class has only finitely many conjugates, can one write it as a linear combination of first Chern classes?

This guide follows the proof in characteristic zero from a Galois orbit to a Hodge class and back to a line bundle.
Along the way we explain which part of the period comparison is needed, why the argument works at every prime, and how to keep torsion when passing to integral coefficients.

*This project introduces no new mathematics.*
OpenAI proved the Mumford–Tate inclusion for arbitrary smooth projective varieties in its [Lean library](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L1427-L1432).
At the pinned revision this general result appears only in Lean.
The [accompanying paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L70-L77) treats abelian varieties and 1-motives.
We use this Lean theorem to formalize the [classical deduction](https://www.math.ru.nl/~bmoonen/Papers/TMTCC1.pdf#page=1) of Tate for divisors from Mumford–Tate comparison and Lefschetz (1,1).
We also formalize the cycle maps, the open case, descent and integral coefficients.
See [which arguments come from each source](https://github.com/adamtopaz/tate-conjecture/blob/9ed28563f7dd6f3b62233233d50554adea704f71/docs/comparison.md).

This is a working account of a Lean formalization developed with AI agents.
Read the [Lean statements](https://github.com/adamtopaz/tate-conjecture/blob/836c9f218d8581a99bc86614be1db20234c57a7a/Tate/Divisors.lean) alongside the exposition, or start with the [standalone challenge](https://github.com/adamtopaz/tate-conjecture/blob/836c9f218d8581a99bc86614be1db20234c57a7a/ComparatorChallenges/TateDivisors/Challenge.lean).
The final chapter explains the scope and limits of the checks.
The [project repository](https://github.com/adamtopaz/tate-conjecture) tracks further work.

# The statements
%%%
tag := "statement"
%%%

Let $`k` be a finitely generated field of characteristic zero, $`L` an algebraic closure, $`G=\operatorname{Gal}(L/k)`, and $`\ell` a prime.
For a smooth quasi-projective $`k`-scheme $`X`, write $`Y=X_L`.
The two coefficient rings in this guide are $`R=\mathbf Q_\ell` and $`R=\mathbf Z_\ell`.
Write
$$`\begin{aligned} H_R&=H^2_{\mathrm{ét}}(Y,R(1)),\\
T_R&=\{v\in H_R\mid Gv \text{ is finite}\}.\end{aligned}`

*Geometric statement.* For either coefficient ring the potential Tate classes are precisely the span of the divisor classes.
$$`T_R=\left\langle c_1(M)\mid M\in\operatorname{Pic}(Y)\right\rangle_R.`

*Arithmetic statement.* With rational coefficients, the fixed vectors come from line bundles on the ground scheme.
$$`H_{\mathbf Q_\ell}^{G}=\left\langle c_1(M_L)\mid M\in\operatorname{Pic}(X)\right\rangle_{\mathbf Q_\ell}.`

For projective $`X` we can specify the source precisely.
Modulo algebraic equivalence, line bundles form the Néron–Severi group $`\operatorname{NS}(Y)`. Its cycle map gives
$$`R\otimes_{\mathbf Z}\operatorname{NS}(Y)\xrightarrow{\;\sim\;}T_R.`
The map is uniquely specified by $`1\otimes[M]\mapsto c_1(M)`.

Taking invariants on both sides makes sense even over $`\mathbf Z_\ell`.
This gives a statement about fixed *geometric* Néron–Severi classes.
To reach the arithmetic statement involving line bundles on $`X` itself we use averaging, where division by integers matters.

## A short direct proof
%%%
tag := "short-proof"
%%%

Suppose first that $`X` is projective.
Choose an embedding $`L\hookrightarrow\mathbf C`.
On $`H^2(X)(1)`, [OpenAI's Lean proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Rational.lean#L69-L85) places the Mumford–Tate group after scalar extension inside connected algebraic monodromy.
A Galois-fixed vector is therefore fixed by the Mumford–Tate group.
Since invariants commute with scalar extension, the vector lies in the $`\mathbf Q_\ell`-span of rational Hodge classes.
Lefschetz (1,1) and compatibility of Chern classes express it as a linear combination of Chern classes of line bundles on $`X_L`.
Choose a finite Galois extension $`E/k` over which these bundles are defined.
Averaging over $`\operatorname{Gal}(E/k)` fixes the vector and replaces each bundle's class by the class of its norm on $`X` divided by $`[E:k]`.

For smooth quasi-projective $`X`, weights put every fixed vector in the image of restriction from a smooth projective compactification.
Semisimplicity on the compactification gives a fixed lift.
Apply the projective case and restrict the line bundles to $`X`.
This proves the rational arithmetic statement.
The [short proof in the README](https://github.com/adamtopaz/tate-conjecture#a-short-direct-proof) links the precise comparison results.

## Reading the Lean statements
%%%
tag := "notation"
%%%

In `Tate.FieldBase`, the geometric fiber is `bar X L`. The twist is built into the Galois action `rhoTw X L ℓ`.
The parameter `t : L →+* ℂ` picks compatible coordinates on the Tate line by choosing roots of unity with complex value $`\exp(2\pi i/\ell^n)`.
The embedding exists, and the result holds for every choice.

```
public theorem geometric :
    potential X L ℓ = divisorSpan X L t ℓ
```

Here `potential` is the finite-orbit subspace.
The submodule `divisorSpan` uses all line bundles on the geometric fiber.
The arithmetic statement instead uses `groundSpan`, formed by pulling back line bundles from the ground scheme.

```
public theorem arithmetic (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ groundSpan X L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw X L ℓ τ v = v
```

In this notation `X` is a smooth projective scheme.
The theorems `geometric_open` and `arithmetic_open` take the same form under the weaker quasi-projectivity assumption.
The field hypothesis `Algebra.EssFiniteType ℚ k` means finite generation as a field. It permits transcendence over the rationals.

# From Galois orbits to Hodge classes
%%%
tag := "projective"
%%%

Assume in this chapter that $`X` is smooth and projective.
Consider the single difficult implication
$$`v\in T_{\mathbf Q_\ell}\ \Longrightarrow\ v\in\langle c_1(M)\rangle_{\mathbf Q_\ell}.`
The coefficients of $`v` can be arbitrary $`\ell`-adic numbers.
For instance, even on a projective line there is no reason why the multiplier of the hyperplane class should be rational.
Our task is to find *rational generators* for a subspace containing $`v`.

## Account for the twist
%%%
tag := "twist"
%%%

Fix an embedding $`t:L\hookrightarrow\mathbf C` and restrict it to $`s:k\hookrightarrow\mathbf C`.
Artin comparison identifies the scalar extension of a rational Betti basis with a basis of étale cohomology.
Write $`\rho` for the action by pullback in these coordinates, and $`\chi_\ell` for the cyclotomic character.
The action relevant to divisor classes is
$$`\rho_{\mathrm{tw}}(\sigma)=\chi_\ell(\sigma)\,\rho(\sigma).`

There is a reason to realize the twist geometrically.
The specialization theorem applies to systems generated by smooth projective cohomology.
In degree two the cohomology of the projective line has Hodge type $`(1,1)` and Galois character $`\chi_\ell^{-1}`.
Its dual supplies both the desired character and Hodge type $`(-1,-1)`.
The comparison on the projective line over $`\mathbf Q` and base change identify this dual with the Tate line at $`s`.
Tensoring with this line stays inside the class of systems covered by specialization.
In Lean this is the role of `Tate.generated_twist`.

## Use the inclusion in the right direction
%%%
tag := "inclusion"
%%%

For the matrix calculation, use the field embedding `stdEmb ℓ` of $`\mathbf Q_\ell` into $`\mathbf C` fixed by the specialization theorem.
No continuity of that embedding is used.
Let $`A` be the Zariski closure of the twisted monodromy in these coordinates, and let $`A^\circ` be its identity component.
A finite orbit is Zariski closed.
The orbit map on $`A` has image in this finite set, since the preimage of the set is closed and contains a dense subgroup.
On the connected component $`A^\circ` the image is a single point, which must be $`v`.
Thus $`A^\circ` fixes $`v`.
The Lean lemma `Tate.connected_le_stabilizer` obtains the same conclusion using the finite index of the stabilizer.

The essential input from OpenAI's period comparison is the inclusion
$$`\operatorname{MT}_s\ \subseteq\ A^\circ`
for the twisted system at the chosen embedding.
Here $`\operatorname{MT}_s` is the Mumford–Tate group of its rational Hodge structure, in complex coordinates.
The result applies to the action obtained by restricting complex automorphisms fixing $`s(k)` to $`t(L)`.
Its orbit is still finite.
The inclusion suffices even when it is strict.
The stronger statement about equality at very general embeddings can be omitted.

## Which comparison theorem applies?
%%%
tag := "comparison-scope"
%%%

OpenAI's [Mumford–Tate paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L70-L77) announces results for abelian varieties and 1-motives.
Our $`X` can be any smooth projective scheme.
What lets us apply a comparison theorem to $`H^2(X)(1)`?

In the pinned Lean library, [the generators](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Statement.lean#L16-L22) include cohomology in every degree of every smooth projective scheme.
This includes $`H^2(X)` and $`H^2(\mathbf P^1)`.
The construction of the twist above therefore puts the required system in the class covered by [specialization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MumfordTate/Spec/Statement.lean#L110-L138).
In [the local proof](https://github.com/adamtopaz/tate-conjecture/blob/9ed28563f7dd6f3b62233233d50554adea704f71/Tate/FieldHodge.lean#L61-L79), `generated_twist` establishes eligibility and `hz.contained` gives the inclusion.

A [separate Lean check](https://github.com/adamtopaz/tate-conjecture/blob/9ed28563f7dd6f3b62233233d50554adea704f71/scripts/CheckComparison.lean) spells out the two matrix groups on cohomology in an arbitrary degree.
In an Artin-compatible basis it identifies the étale matrices with actual Galois pullbacks.
It verifies inclusion at every embedding and equality away from a countable union of proper hypersurfaces in transcendence-basis coordinates.
Over a number field these coordinates form the empty tuple, so the equality holds at every embedding.

## Descend the span
%%%
tag := "rational-span"
%%%

The rational Hodge vectors in the twisted structure are the rational points fixed by the Mumford–Tate group.
The fixed subspace over $`\mathbf C` is their complex span.
One way to understand this step is to write invariance as linear equations over $`\mathbf Q` using the rational group action. Taking kernels commutes with extension of scalars.
The formal proof uses the corresponding invariant-span theorem for realization systems in `InvariantSpan`.

Let $`W` be this rational space of Hodge vectors.
We know the image of $`v` lies in $`\mathbf C\otimes_{\mathbf Q}W`.
Test membership in $`\mathbf Q_\ell\otimes_{\mathbf Q}W` by projecting onto the quotient.
A nonzero vector in the quotient remains nonzero after extension to $`\mathbf C`.
Consequently $`v` already belongs to the $`\mathbf Q_\ell`-span.

After undoing the twist, a rational Hodge vector belongs to
$$`F^1H^2_B(X_s,\mathbf C)\cap H^2_B(X_s,\mathbf Q).`
For a rational vector membership in $`F^1` implies membership in its complex conjugate as well.
In weight two this is precisely type $`(1,1)`.
The Lean theorem `Tate.FieldBase.finite_mem_hodge_span` finishes the argument up to this point.

## Recover the line bundles
%%%
tag := "lefschetz"
%%%

Pull a rational generator $`w` across base change to $`Y`.
Choose a nonzero integer $`d` and an integral Betti class mapping to $`dw`.
This is possible by localization, even when integral Betti cohomology has torsion.
The integral lift still complexifies into $`F^1`.

[Integral Lefschetz (1,1)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Kernel.lean#L652-L658) in OpenAI's library gives a line bundle $`M` on $`Y` representing the class.
It matters here that the line bundle exists over the specified algebraically closed field $`L`.
OpenAI's [finite-level comparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Etale.lean#L489-L497) identifies the reduction of the Betti Chern class with the Kummer class of the same bundle.
[Our construction](https://github.com/adamtopaz/tate-conjecture/blob/9ed28563f7dd6f3b62233233d50554adea704f71/Tate/FieldChern.lean) makes these identifications compatible throughout the tower.
Thus $`w` contributes $`d^{-1}c_1(M)` to the span.
Every nonzero integer has an inverse in $`\mathbf Q_\ell`, including $`\ell`.

The proof in `FieldTate` combines `etLift_mem_divisorSpan` with `finite_mem_hodge_span`.
It runs separately at each prime.
There is no step transferring a theorem proved at one prime to another.

# Finite extensions and the ground field
%%%
tag := "descent"
%%%

The reverse inclusion uses a basic piece of geometry.
Work on the geometric fiber $`Y` of a smooth quasi-projective scheme.
If $`M` is a line bundle and $`B` is ample, choose $`n` so large that both $`B^n` and $`B^n\otimes M` are very ample.
Their difference in the Picard group represents $`M`.
It therefore suffices to treat pullbacks of $`\mathcal O(1)` along maps to projective space.

## Why the stabilizer is open
%%%
tag := "finite"
%%%

Such a map is described by finitely much data over $`L`.
Because $`L/k` is algebraic, this data can be taken over a finite intermediate extension $`E`.
The subgroup $`\operatorname{Gal}(L/E)` preserves the map in the sense needed to fix the pullback line bundle.
Naturality of the Kummer map then gives
$$`\rho_{\mathrm{tw}}(\sigma)c_1(M)=c_1(M)\qquad(\sigma\in\operatorname{Gal}(L/E)).`
A linear combination involves only finitely many line bundles.
Taking a compositum gives a single finite extension fixing the sum, with either choice of coefficients.

Combining this observation with geometric Tate identifies three conditions on a class.

* It has finite Galois orbit.
* Its stabilizer is open for the Krull topology.
* It is fixed over a finite extension inside $`L`.

The passage from finite orbit to an open stabilizer uses geometric representatives.
A claim about all abstract subgroups of finite index in profinite groups would be too strong.

## Norms and averages
%%%
tag := "norm"
%%%

Suppose $`v` is fixed by all of $`G`.
Write it as a $`\mathbf Q_\ell`-linear combination of geometric classes.
After the very ample reduction, choose a finite quotient $`P` through which the action on the relevant maps factors.
For a single such map, the tensor product of its conjugate pullback bundles, indexed with multiplicities by $`P`, descends to a bundle $`N` on $`X`.
The construction in `FieldNorm` uses invariant sections.
Additivity of first Chern classes gives
$$`c_1(N_L)=\sum_{\gamma\in P}\gamma\,c_1(M).`

Now average the expression for $`v` over $`P`.
The left side stays $`v`.
A term $`a_i c_1(M_i)` on the right becomes $`(a_i/|P|) c_1((N_i)_L)`, with $`a_i\in\mathbf Q_\ell` and $`N_i` defined over $`X`.
Thus the average belongs to the ground-field span.
The reverse inclusion follows from functoriality.

This operation uses $`1/|P|`.
If $`\ell` divides $`|P|`, the same division cannot be made in $`\mathbf Z_\ell`.
The integral result below identifies invariant classes on the geometric fiber, leaving integral descent of line bundles to $`X` outside its scope.

# Extending a class across the boundary
%%%
tag := "boundary"
%%%

Let $`j:U\hookrightarrow X` be an open immersion into a smooth quasi-projective scheme.
Use rational $`\ell`-adic coefficients in this chapter.
The image theorem says that every finite-orbit class on $`U` extends to $`X`.
In particular, take $`X` to be a smooth projective compactification.
To apply projective Tate one must also choose the extension with *finite orbit*.
These are two separate steps.

The implication from a projective compactification to the open case is classical.
See [Kahn, Proposition 5(b)](https://webusers.imj-prg.fr/~bruno.kahn/preprints/Tate-pour-les-diviseurs-ENT.pdf#page=6).
Here we give an explicit argument using weights on the projective strata and semisimplicity on the compactification.

## Dualize the extension problem
%%%
tag := "pair"
%%%

Start with a smooth projective $`X` of pure dimension $`d` and a simple normal crossings boundary $`D=X\setminus U`.
Write $`a=d-1` and $`n=2a`.
After comparison and extension of scalars we can test membership in the image on complex Betti cohomology.
The resulting vector $`x` on $`U` is fixed under the twisted action of a finite-index subgroup $`H` of the complex automorphisms fixing the embedded ground field.

Poincaré duality turns $`x` into a functional on
$$`H^n_c(U,\mathbf C)(a)=H^n(X,D;\mathbf C)(a).`
The functional is $`H`-invariant.
Indeed, the twists add up to $`d`, cancelling the character by which the top-degree pairing scales.
Functoriality makes restriction adjoint to the map
$$`H^n(X,D;\mathbf C)(a)\longrightarrow H^n(X,\mathbf C)(a).`
The functionals coming from $`X` are exactly those that vanish on the kernel $`K` of this map.
This is the argument in `Annihilator`.

## Account for every boundary stratum
%%%
tag := "weights"
%%%

Use the diagram of intersections of the boundary components to compute the relative group.
The empty intersection is the ambient variety.
Removing that vertex and shifting gives a complex whose cohomology maps onto $`K`.
An intersection of $`m\ge 1` components contributes in ordinary cohomological degree $`n-m`.
It is smooth and projective.
Its weight after the twist is
$$`(n-m)-2a=-m.`

In particular the weight is never zero.
By purity the Mumford–Tate group on the stratum contains a scalar acting as $`2^{-m}`.
Specialization places this scalar in connected monodromy, which survives passage to the finite-index subgroup.
A coset modulo a stable subspace is fixed by a Zariski closed condition on the acting group.
If the coset is fixed by $`H`, it is therefore fixed by $`2^{-m}` and so is zero.

Why test cosets?
Taking a quotient can create fixed vectors.
Instead use the property that *every* quotient by a stable subspace has no nonzero fixed vector.
It passes to subquotients and extensions.
For example, given $`A\to B\to C` exact at $`B`, a fixed coset modulo $`T\subset B` maps to a fixed coset in $`C/\operatorname{im}T`.
If that coset vanishes, subtract a representative in $`T` to lift the class from $`A`.
Its lift is fixed modulo the inverse image of $`T` and vanishes there by the same property for $`A`.

Induction over the diagram now gives the property for $`K`.
A nonzero invariant functional on $`K` would give a trivial one-dimensional quotient, a contradiction.
This proves extension without splitting any boundary filtration.
The modules `Cube`, `Peel` and `PureWeight` carry out the calculation.

## Choose a finite-orbit extension
%%%
tag := "lift"
%%%

First decompose the ambient scheme into open and closed pieces of constant dimension.
Choose a smooth projective compactification of each piece.
Resolve the boundary of the open subscheme in this compactification, leaving the open subscheme unchanged.
The resulting proper modification between smooth projective schemes preserves the image of restriction to the open subscheme.
In the direction we need, `Dimension` uses `range_pullH_an_le_of_modification` to bring the lift back to the original compactification.
To return to $`\mathbf Q_\ell`, project to the cokernel of restriction and use injectivity under extension of scalars.

For a smooth projective compactification, the specialization theorem also supplies semisimplicity of twisted degree-two cohomology over $`\mathbf Q_\ell`.
Choose a Galois-stable complement of the kernel of restriction.
Each class in the image has a unique lift to this complement, and the lifting map is equivariant.
It therefore takes finite orbits to finite orbits.
Apply projective Tate to the lift and restrict its line bundles to $`U`.

This proves the geometric result for smooth quasi-projective schemes.
The argument uses specialization on projective pieces only.
The same norm argument as before gives the rational arithmetic result.

# Integral classes and torsion
%%%
tag := "integral"
%%%

Rationalization can erase an entire cohomology class.
We want a membership test that is still valid in the presence of this torsion.
The test works because the *quotient by divisor classes* is torsion-free.

## Divide a Chern class
%%%
tag := "division"
%%%

Let $`B=H^2_B(Y_t,\mathbf Z)` be integral Betti cohomology.
Let $`P\subseteq B` be the subgroup generated by first Chern classes.
Products and duals of line bundles give addition and negation, so every member of $`P` is a single Chern class.

Suppose $`nx=c_1(M)` for $`x\in B` and $`n>0`.
Reduction modulo $`n` gives zero.
By Artin comparison and the Kummer sequence the bundle $`M` has an $`n`-th root $`N`.
This only gives
$$`n\bigl(x-c_1(N)\bigr)=0.`
The difference may be nonzero.
The Bockstein map for reduction modulo $`n` hits exactly the $`n`-torsion of $`B`.
Comparison with Kummer theory realizes the difference as the class of an $`n`-torsion line bundle $`D`.
Then $`N\otimes D` has Chern class exactly $`x`.

The upstream lemma `c1_division` includes this correction.
The proof of `saturated_c1` uses it to show $`nx\in P\Rightarrow x\in P`.
Taking $`M` trivial already shows that all torsion in $`B` lies in $`P`.

## Reflect membership back to integral cohomology
%%%
tag := "reflect"
%%%

The quotient $`B/P` is torsion-free and hence flat over $`\mathbf Z`.
Tensoring with it preserves the injection $`\mathbf Z_\ell\hookrightarrow\mathbf Q_\ell`.
We get an injection
$$`\mathbf Z_\ell\otimes_{\mathbf Z}(B/P)\ \hookrightarrow\ \mathbf Q_\ell\otimes_{\mathbf Z}(B/P).`
By right exactness, a class maps to zero on either side exactly when its representative belongs to the corresponding extended span.
Integral Artin comparison carries this statement to the compatible systems of Kummer classes.
Thus for every integral class $`u`,
$$`u_{\mathbf Q_\ell}\in\langle c_1(M)\rangle_{\mathbf Q_\ell}\ \Longrightarrow\
u\in\langle c_1(M)\rangle_{\mathbf Z_\ell}.`

A finite orbit remains finite under rationalization.
Apply rational Tate and the membership test to obtain the integral inclusion.
For the converse use the projective maps defining very ample bundles, just as in the rational case.
This proves integral geometric Tate for smooth quasi-projective schemes.

## Identify the source
%%%
tag := "source"
%%%

The kernel of the integral Betti first Chern class on $`\operatorname{Pic}(Y)` is its maximal divisible subgroup.
Write $`\operatorname{PicQ}(Y)` for the quotient.
Despite the letter Q in this name, the quotient is an integral group.
For smooth projective schemes this kernel is the subgroup of algebraically trivial bundles, giving $`\operatorname{NS}(Y)`.

Both coefficient rings $`R` are flat over $`\mathbf Z`, so the induced injection of the quotient into $`B` remains injective after tensoring with $`R`.
Under Artin comparison the image of this injection is exactly the finite-orbit submodule of $`H_R`.
The isomorphism is uniquely determined by $`1\otimes[M]\mapsto c_1(M)` because every class in the quotient has a line bundle representative.

For projective $`X`, pullback acts on $`\operatorname{NS}(Y)` and the cycle isomorphism is equivariant.
A fixed vector automatically has finite orbit, so taking fixed elements gives
$$`\bigl(R\otimes_{\mathbf Z}\operatorname{NS}(Y)\bigr)^G\ \simeq\ H_R^G.`
Here both $`\mathbf Q_\ell` and $`\mathbf Z_\ell` work.
Taking fixed elements of an equivariant isomorphism requires no division.

# How the Lean proof is checked
%%%
tag := "verification"
%%%

The proof uses Lean 4.34.1 and mathlib together with [OpenAI's mathematical library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
This chapter describes the statements, the supply of comparison proofs and the checks on the resulting terms.

## Read the objects first
%%%
tag := "objects"
%%%

`SchFT k` packages a separated scheme of finite type over the spectrum of $`k`.
Smoothness and projectivity are hypotheses on its structure map.
The scheme underlying `bar X L` is the fiber product with the spectrum of $`L`.
The automorphism `act X L τ` fixes the projection to $`X` and covers the spectrum map of $`\tau`.
Pullback acts on cohomology in the opposite direction, giving the left Galois action.

At level $`n` the [étale tower](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Et/Adic.lean#L594-L613) uses the cohomology of the constant sheaf with coefficients $`\mathbf Z/\ell^n`.
Its limit is `Et.cohomZ` and its rationalization is `Et.cohomQ`.
The Tate twist is recorded in the action.
The [first Chern class](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Etale.lean#L93-L100) uses the negative Kummer boundary of the frame cocycle in the library's sign convention.
At every level, the compatible root chosen by $`t` identifies the roots of unity with the constant coefficient group.

The [Néron–Severi group](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/NeronSeveri.lean#L28-L44) is defined using differences of fibers of line bundles in connected algebraic families.
In particular the definition of the source is independent of the cycle map.

## Supply the hypotheses
%%%
tag := "assembly"
%%%

The projective reduction in `FieldTate` takes explicit inputs.
The specialization theorem gives the inclusion for every embedding, together with the data needed to read the realization.
Other inputs account for the two actions on the Tate line, comparison of filtrations, Artin comparison, analytic regularity, the laws for first Chern classes, analytic connectivity and algebraization.
The open case also uses resolution, Poincaré duality, Betti Künneth and a comparison for the diagram of boundary strata, with the mixed theory supplying the Hodge comparison.
Identification of the source uses the theorem about the kernel of the Picard class map.

`Geometry` and `Specialization` assemble these inputs from the upstream proofs.
The [period comparison file](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean#L1427-L1432) includes more results than this argument needs.
We instantiate the relevant assembly steps under local names so the closure of imports stays smaller.

The final theorems in `Tate.Divisors` have no comparison assumptions.
For example, the integral projective result identifies the source and fixes the normalization of the map.

```
public theorem neronSeveri_integral :
    ∃! e : ℤ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clNS (bar X L) M)).val = c1Z (bar X L) t ℓ M
```

In `Tate.Fixed` the corresponding equivalence on invariants has the following type.

```
def fixedZ :
    Representation.invariants (galoisNSBase X L ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]]
      Representation.invariants (rhoTwZ X L ℓ)
```

The formula `fixedZ_apply` identifies its value with the value of the same cycle map on the underlying vector.
This prevents an abstract isomorphism unrelated to Chern classes from substituting for the asserted map.

## Audit the statement without a complex embedding
%%%
tag := "challenge"
%%%

The [Comparator challenge](https://github.com/adamtopaz/tate-conjecture/blob/836c9f218d8581a99bc86614be1db20234c57a7a/ComparatorChallenges/TateDivisors/Challenge.lean) imports the geometry and étale cohomology it needs without importing the Tate proof.
Look first at `Assertions`.
It gives the Galois action on the fiber product, the positive cyclotomic twist, and the generators of each span.
The two theorem holes ask for these assertions in the projective and quasi-projective cases.

The formulation uses no embedding into $`\mathbf C`.
It requires the existence of compatible primitive roots of orders $`\ell^n`.
For *every* such system it asks for a unique class map with the specified Kummer components and the three span properties.
The [solution](https://github.com/adamtopaz/tate-conjecture/blob/836c9f218d8581a99bc86614be1db20234c57a7a/ComparatorChallenges/TateDivisors/Solution.lean) uses an embedding internally to produce one system.
Two systems differ at level $`n` by a unit modulo $`\ell^n`.
These units and their inverses are compatible as $`n` varies.
They give an element of $`\mathbf Z_\ell^\times` and its inverse, so a change of coordinates rescales every generator by the same unit and preserves each span.

The [tests on the projective line](https://github.com/adamtopaz/tate-conjecture/blob/836c9f218d8581a99bc86614be1db20234c57a7a/scripts/CheckKummer.lean) give a concrete check.
Before applying Tate, they compute a free rank-one module with trivial action after twisting.
Applying the integral span statement gives, for each prime, one geometric line bundle whose Kummer class has order exactly $`\ell^n` for every $`n`, in every choice of primitive coordinates.

## Check the statements and the bodies
%%%
tag := "checks"
%%%

A deduction with a missing comparison input can have only the usual logical axioms.
Three checks address different questions.

* `CheckStatements.lean` imports the final results and applies them to expanded statements.
  It checks the action by pullback multiplied by the cyclotomic character, the Kummer classes at finite level and the finite-extension formulation.
* `Audit.lean` checks Lean's axiom dependencies for 135 declarations.
  The permitted list contains `propext`, `Classical.choice` and `Quot.sound`.
* `Replay.lean` reads declaration bodies, including private proofs, starting from the 34 results and maps in `Divisors` and `Fixed`.
  It rejects missing, unsafe and partial dependencies and checks the axioms along the way.
  With replay enabled, it also submits the dependency graph to Lean's kernel in an empty environment.

The first completed build checked 3,277 OpenAI source files against the pinned revision and used ten reviewed changes in the build copy to reduce the cost of definitional equality checks.
Two auxiliary statements use a transparent abbreviation to present the same map.
The client examples and both axiom inspections passed.
Inspection of the 34 roots reached 239,145 declarations and exactly the three listed axioms.

Full replay uses the same kernel as Lean.
The mathematical meanings of the definitions still require inspection, which is why we began with the schemes, actions and cycle classes.
The scope is characteristic zero throughout.
See the [verification record](https://github.com/adamtopaz/tate-conjecture/blob/main/docs/checks.md) for the checks performed and the [Comparator instructions](https://github.com/adamtopaz/tate-conjecture/blob/main/ComparatorChallenges/README.md) to compare the challenge with the solution.

# Software credits
%%%
tag := "credits"
number := false
%%%

This manual is built with [Verso](https://github.com/leanprover/verso), distributed under the [Apache License 2.0](Verso-LICENSE.txt).
It includes the following open-source software.

{licenseInfo}

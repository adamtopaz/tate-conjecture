# Divisor classes with integral coefficients

Let $X$ be a smooth quasi-projective scheme over a finitely generated field $k$ of characteristic zero. Fix an algebraic closure $L$, an embedding $L\hookrightarrow\mathbf C$ and a prime $\ell$. Write $Y=X_L$, $G=\mathrm{Gal}(L/k)$ and

$$
H_R=H^2_{\mathrm{ét}}(Y,R(1)),\qquad
T_R=\{v\in H_R\mid \#(Gv)<\infty\}
$$

for $R=\mathbf Z_\ell$ or $\mathbf Q_\ell$. The integral group is the inverse limit over coefficients modulo $\ell^n$. The embedding chooses compatible roots of unity for the [Kummer classes](../Tate/FieldChern.lean). In these coordinates Galois acts by pullback multiplied by the cyclotomic character.

**For both coefficient rings, $T_R$ equals the $R$-span of the Chern classes of line bundles on $Y$.** This includes all $\ell$-primary torsion in integral cohomology. [Divisors](../Tate/Divisors.lean) supplies the [comparison and geometric inputs](inputs.md), including the theorem identifying the kernel of the integral Betti class. For projective $X$, [Fixed](../Tate/Fixed.lean) supplies the Galois-equivariant cycle maps on geometric Néron–Severi groups after extension of scalars.

## Which divisor group maps to cohomology?

For a smooth projective scheme, $\mathrm{NS}(Y)$ is the Picard group modulo algebraic equivalence. For a smooth quasi-projective scheme we use the integral quotient

$$
\mathrm{PicQ}(Y)=\mathrm{Pic}(Y)/\mathrm{Pic}(Y)_{\mathrm{div}},
$$

where the denominator is the largest divisible subgroup. The [definition of `PicQ`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/NeronSeveri.lean#L36-L87) involves no scalar extension. In the smooth projective case `Picard.Kernels` identifies the divisible subgroup with the algebraically trivial classes, so the two descriptions agree.

Write $D(Y)$ for the group in the appropriate row below. The cycle map gives the unique $R$-linear isomorphism

$$
R\otimes_{\mathbf Z}D(Y)\ \xrightarrow{\ \sim\ }\ T_R,
\qquad 1\otimes[M]\longmapsto c_1(M).
$$

| Source before scalar extension | Over ℚℓ | Over ℤℓ |
| --- | --- | --- |
| Smooth projective, NS | [`nsEquivPotential`](../Tate/Neron.lean) | [`nsEquivPotentialZ`](../Tate/IntegralTate.lean) |
| Smooth quasi-projective, PicQ | [`picQEquivPotential`](../Tate/OpenPicard.lean) | [`picQEquivPotentialZ`](../Tate/IntegralTate.lean) |

The integral Betti Chern class has kernel $\mathrm{Pic}(Y)_{\mathrm{div}}$ by `Picard.Kernels`. Both coefficient rings are flat over $\mathbf Z$, so tensoring preserves the resulting injection. [Integral Artin comparison](../Tate/IntegralNeron.lean) carries the Betti class to the compatible system of Kummer classes and commutes with rationalization. [Uniqueness](../Tate/Unique.lean) follows because every class of $D(Y)$ has a line bundle representative.

## Why rational Tate gives integral geometric Tate

The key step is to detect membership in the integral divisor span after rationalization. Let $B$ be integral Betti cohomology in degree two and $P$ the span of the integral first Chern classes in $B$. Tensor products and duals of line bundles realize addition and negation, so every element of $P$ is a single Chern class.

Suppose $n x=c_1(M)$ for $x\in B$ and $n>0$. The mod-$n$ Kummer class vanishes, so $M$ has an $n$-th root $N$. The difference $x-c_1(N)$ may be nonzero $n$-torsion. The upstream [division theorem](inputs.md#divisor-groups-and-integral-coefficients) uses the Bockstein map and Artin comparison to realize that difference by an $n$-torsion line bundle. Tensoring this bundle with $N$ realizes $x$ exactly. Thus $P$ is saturated.

Now $B/P$ is torsion-free and hence flat over $\mathbf Z$. Therefore

$$
\mathbf Z_\ell\otimes_{\mathbf Z}(B/P)
\longrightarrow
\mathbf Q_\ell\otimes_{\mathbf Z}(B/P)
$$

is injective. By right exactness of tensor product this detects membership in the extended divisor span. The argument needs injectivity only on the quotient. In particular, any integral class killed by rationalization already belongs to the integral divisor span. See [Saturation](../Tate/Saturation.lean) and [ChernSaturation](../Tate/ChernSaturation.lean).

A finite integral orbit stays finite under rationalization. Rational Tate puts its image in the rational divisor span, so saturation puts the original class in the integral span. Conversely, [IntegralOrbit](../Tate/IntegralOrbit.lean) writes each line bundle class as a difference of very ample classes. Their projective maps descend to finite extensions and thus have finite orbits already over $\mathbf Z_\ell$.

## Fixed classes and the ground field

A fixed class has a one-element orbit. For projective $X$, pullback on line bundles induces the action on geometric NS. The cycle maps are equivariant, giving

$$
\bigl(R\otimes_{\mathbf Z}\mathrm{NS}(Y)\bigr)^G
\ \simeq\ H_R^G.
$$

With **rational coefficients**, [norm descent](../Tate/FieldDescent.lean) identifies $H_{\mathbf Q_\ell}^G$ with the span of classes of line bundles pulled back from $X$, also for smooth quasi-projective $X$. Averaging divides by the order of a finite quotient. [NeronAction](../Tate/NeronAction.lean) gives the projective invariant-space equivalence `nsEquivInvariants`.

With **integral coefficients**, the order of that quotient can be divisible by $\ell$. [IntegralAction](../Tate/IntegralAction.lean) and [IntegralTate](../Tate/IntegralTate.lean) identify fixed classes with fixed elements of the geometric NS module via `nsEquivInvariantsZ_of_specialization`. This statement makes no assertion that these classes come from line bundles on $X$ with integral coefficients.

## Taking invariants first

The usual rational statement, for instance [Skorobogatov and Zarhin, equation (4)](https://www.ma.imperial.ac.uk/~anskor/SZ-JAG.pdf#page=6), takes invariants on the integral geometric Néron–Severi group **before** extending scalars. The [client check](../scripts/CheckInvariants.lean) deduces both versions of the cycle isomorphism for smooth projective $X$ from [Fixed](../Tate/Fixed.lean). For $R=\mathbf Q_\ell$ or $\mathbf Z_\ell$ it gives

$$
R\otimes_{\mathbf Z}\mathrm{NS}(Y)^G
\xrightarrow{\ \sim\ }
\bigl(R\otimes_{\mathbf Z}\mathrm{NS}(Y)\bigr)^G
\xrightarrow{\ \sim\ } H_R^G.
$$

The first map takes $a\otimes x$ to the same tensor with $x$ viewed in $\mathrm{NS}(Y)$. The composite takes $a\otimes [M]$ to $a\,c_1(M)$ whenever the geometric class $[M]$ is fixed. The bundle $M$ itself need not be defined over $k$.

Here is why the first arrow is an isomorphism even for an infinite group and with torsion present.

1. The integral Betti Chern class embeds $N=\mathrm{NS}(Y)$ into finitely generated integral cohomology by the [upstream Picard kernel theorem](inputs.md#divisor-groups-and-integral-coefficients). Thus $N$ is finitely generated over $\mathbf Z$.
2. The abelian group $\mathrm{End}_{\mathbf Z}(N)$ is Noetherian. Choose finitely many of the operators $\rho(g)-1$ spanning the same $\mathbf Z$-submodule as all of them. Their common kernel is $N^G$.
3. Tensor the exact sequence $0\to N^G\to N\to N^r$ for these $r$ operators with the flat $\mathbf Z$-module $R$. The finite product identifies with the corresponding product after base change. The resulting kernel is precisely the fixed submodule after scalar extension.

This proof avoids any division by a group order. It gives no integral descent statement for line bundles on $X$.

After [building the project](../README.md#reproduce-a-check), check the two equivalences, their values on tensors and Chern classes, and the axiom lists with

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 -DautoImplicit=false scripts/CheckInvariants.lean
```

The file is a separate application of the main proof. It adds no imports to the theorem modules or the challenge.

# Why a Tate class lifts across the boundary

Let $k$ be a finitely generated field of characteristic zero with algebraic closure $L$. For any open immersion $j\colon U\hookrightarrow X$ into a smooth quasi-projective $k$-scheme, the [image theorem](../Tate/Boundary.lean) gives

$$
\{v\in H^2_{\rm ét}(U_L,\mathbf Q_\ell(1)) \mid \#\mathrm{Gal}(L/k)v<\infty\}
\subseteq \operatorname{im}(j^*).
$$

Here the source of $j^*$ is the corresponding group on $X_L$. The proof uses specialization for **projective** cohomology and Artin comparison for the open scheme. [Divisors](../Tate/Divisors.lean) supplies all the [inputs](inputs.md) and exports this result as `Tate.FieldBase.potential_le_range`.

## The image calculation

Choose an embedding $L\hookrightarrow\mathbf C$. In [FieldGauge](../Tate/FieldGauge.lean) and [GaugeOrbit](../Tate/GaugeOrbit.lean), a finite-orbit class gives a complex Betti vector $x$ fixed by the twisted action of a finite-index subgroup $H$ of the automorphisms of $\mathbf C$ fixing the embedded ground field. Extension of scalars detects membership in the image of restriction. It suffices to work with $x$.

First take $X$ smooth projective of pure dimension $d$ with a simple normal crossings boundary $D$. Put $a=d-1$ and $n=2a$. The functional given by pairing with $x$ on

$$
H^n_c(U,\mathbf C)(a)=H^n(X,D;\mathbf C)(a)
$$

is $H$-invariant. The Betti Künneth formula enters the proof that the untwisted pairing scales by $\chi^d$, where $\chi$ denotes the **inverse** cyclotomic character in the gauge conventions. The twists on the two arguments supply $\chi^{-1}$ and $\chi^{-(d-1)}$. By perfectness and functoriality of the two pairings, $x$ comes from $X$ precisely when the functional kills the kernel of the map to $H^n(X,\mathbf C)(a)$. See [Annihilator](../Tate/Annihilator.lean).

Resolve $D$ using the cube of closed intersections. [Cube](../Tate/Cube.lean) identifies the kernel as a quotient of the cohomology of the shifted punctured cube. An intersection of $m\geq1$ components contributes in ordinary degree $n-m$ and has weight
$$
(n-m)-2a=-m.
$$
The formula also works for $d=0$ using integer degrees and twists.

## Why subquotients matter

For a family of operators on $V$, consider the assertion that every quotient by a stable subspace has zero fixed space. Given an exact sequence $A\to B\to C$ and a vector in $B$ fixed modulo a stable subspace $T$, its projection to $C$ lies in the image of $T$ if the assertion holds for $C$. Subtract a representative from $T$, lift to $A$, and apply the assertion there modulo the inverse image of $T$. This proves the assertion for $B$. [NoInvariants](../Tate/NoInvariants.lean) and [Peel](../Tate/Peel.lean) implement the induction.

For each projective intersection, the connected monodromy inclusion and purity put the scalar $2^{-m}$ in the Zariski closure of the restricted group. Finite index retains the identity component. Stability of a coset is a closed condition, and a scalar different from one fixes only the zero coset. See [PureWeight](../Tate/PureWeight.lean). The invariant functional must therefore vanish on the boundary kernel. No splitting of the boundary filtration is required.

## From the image to a finite-orbit lift

[Dimension](../Tate/Dimension.lean) handles proper modifications and glues across clopen pieces of fixed dimension. This proves the image inclusion for any smooth quasi-projective target.

To obtain a lift with finite orbit, choose $X$ to be a smooth projective compactification of $U$. After descending the image calculation to $\mathbf Q_\ell$, semisimplicity of the cohomology of $X_L$ gives a Galois-equivariant complement of the kernel. The unique lift in this complement has finite orbit. This step uses [FieldSemisimple](../Tate/FieldSemisimple.lean) and [LiftOrbit](../Tate/LiftOrbit.lean). The projective theorem now applies. Restrict the geometric Chern classes and use norm descent for the rational arithmetic statement.

[Boundary](../Tate/Boundary.lean) combines the steps. [Weights](../Tate/Weights.lean) gives a separate proof of the image calculation over embedded number fields using the comparison theorem on mixed cohomology directly.

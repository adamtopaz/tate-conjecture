module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerCocycle
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Tate for divisors over finitely generated fields of characteristic zero

Read `Assertions` and the two theorem signatures together. Here `Sp` is Spec,
`Line` denotes line bundles, and `Et.cohomZ` is the inverse limit of small
étale cohomology with coefficients ℤ/ℓ^n. Tensoring with ℚℓ gives `Et.cohomQ`.
The action includes the positive Tate twist. No complex embedding is an input.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence KummerRoot

namespace TateDivisors

local instance (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.2⟩

/-- A compatible primitive root of unity of order ℓ^n at every level n. -/
structure Roots (L : Type) [Field L] (ℓ : Nat.Primes) where
  z : ∀ n : ℕ, KummerRoot (ℓ.val ^ n) L
  compat : ∀ {m n : ℕ} (h : m ≤ n), (z n).lower (pow_dvd_pow ℓ.val h) = z m

variable {k L : Type} [Field k] [Field L] {X Y : Scheme.{0}}

/-- A line bundle gives a degree-one class in the sheaf of units. Take
the coboundary of a local frame at each point and pull the class from
the Zariski site to the small étale site. -/
def frames (M : Y.Line) : (UnitsSh Y).H 1 :=
  let frame (u : Y.Rawˣ) : Y.𝒪.unitsAb.D0 :=
    fun x => Additive.ofMul (Units.map (Pi.evalRingHom Y.𝒪 x).toMonoidHom u)
  let cocycle : Y.𝒪.unitsAb.D1 :=
    fun x => Y.𝒪.unitsAb.δ0 (frame (M.exists_frame x).choose) x
  (AbSh.Arrow.ofHom (EtSite.zar Y) (EtO.zar Y).unitsAb).H 1 (Y.𝒪.unitsAb.clLow cocycle)

/-- Trivialize μ_N by z. Use the negative connecting map of the Kummer
sequence, the sign corresponding to the frame convention above. -/
def kummer {N : ℕ} (π : Y ⟶ Sp L) (z : KummerRoot N L) (M : Y.Line) :
    Et.cohom (ZMod N) Y 2 :=
  let e := z.sp.pull π
  let seq : AbSh.ShortExact e.expSh (powSh Y N) :=
    ⟨e.expSh_injective, e.expSh_exact, e.powSh_surjective⟩
  Neg.neg ((AbSh.single.toConst (EtSite Y) 0 (ZMod N)).rg.H 2 (seq.conn (rfl : (1 : ℤ) + 1 = 2) (frames M)))

variable [Algebra k L]

/-- Pullback along this map is the geometric Galois action before twisting. -/
def conjugate (f : X ⟶ Sp k) (σ : Gal(L/k)) :
    pullback f (Sp.map (algebraMap k L)) ⟶ pullback f (Sp.map (algebraMap k L)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Sp.map σ.toRingHom) (by
    rw [Category.assoc, ← Sp.map_comp, show σ.toRingHom.comp (algebraMap k L) =
      algebraMap k L from RingHom.ext σ.commutes]
    exact pullback.condition)

/-- Exact Tate assertions on X over k, with algebraic closure L. Each choice
of roots determines one integral class map with the indicated components.
Over ℚℓ the fixed vectors are spanned by classes of line bundles on X. Over
ℚℓ and ℤℓ the vectors of finite orbit are spanned by geometric classes. -/
def Assertions (f : X ⟶ Sp k) (L : Type) [Field L] [Algebra k L] (ℓ : Nat.Primes) : Prop :=
  let b := Sp.map (algebraMap k L)
  let Y := pullback f b
  let p := pullback.fst f b
  let q := pullback.snd f b
  let χ := fun σ : Gal(L/k) => (cyclotomicCharacter L ℓ σ.toRingEquiv).val
  let ρ := fun (σ : Gal(L/k)) (v : Et.cohomQ Y ℓ 2) =>
    (χ σ : ℚ_[ℓ]) • Et.pullQ ℓ 2 (conjugate f σ) v
  let ρZ := fun (σ : Gal(L/k)) (v : Et.cohomZ Y ℓ 2) =>
    χ σ • Et.pullZ ℓ 2 (conjugate f σ) v
  Nonempty (Roots L ℓ) ∧ ∀ z : Roots L ℓ, ∃! c : Y.Line → Et.cohomZ Y ℓ 2,
    (∀ M n, c M n = kummer q (z.z n) M) ∧
    (let cQ := fun M => (Et.tower Y ℓ 2).toRat (c M)
     (∀ v, (∀ σ, ρ σ v = v) ↔
       v ∈ Submodule.span ℚ_[ℓ] (Set.range fun M : X.Line => cQ (p.lineMap M))) ∧
     (∀ v, (Set.range fun σ => ρ σ v).Finite ↔
       v ∈ Submodule.span ℚ_[ℓ] (Set.range cQ)) ∧
     (∀ v, (Set.range fun σ => ρZ σ v).Finite ↔
       v ∈ Submodule.span ℤ_[ℓ] (Set.range c)))

variable [CharZero k] [Algebra.EssFiniteType ℚ k] (f : X ⟶ Sp k)
  (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]
  (ℓ : Nat.Primes) [Smooth f]

/-- Tate for divisors, smooth projective case. -/
theorem projective [IsProjective f] : Assertions f L ℓ := by
  sorry

/-- Tate for divisors, smooth quasi-projective case. -/
theorem quasiProjective [IsQuasiProjective f] : Assertions f L ℓ := by
  sorry

end TateDivisors

module

public import Tate.Chern
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs

/-!
# Kummer classes over an embedded algebraically closed field

The embedding into ℂ selects compatible coordinates on the Tate line. At
level n the Chern class is the Kummer boundary in those coordinates. The
Galois action on the Tate line is defined intrinsically over the field.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open Arith.Local Cell Deep Groups KummerRoot

/-- Cyclotomic character of the action of Gal(L/k) on L. -/
def cyclo (k L : Type) [Field k] [Field L] [Algebra k L] (ℓ : Nat.Primes) :
    Gal(L/k) →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter L ℓ).comp (MulSemiringAction.toRingAut _ _)

variable {L : Type} [Field L] [IsAlgClosed L]

section Roots

variable (t : L →+* ℂ)

theorem exists_rootMap : ∃ j : qbar →+* L, ∀ x : qbar, t (j x) = (x : ℂ) := by
  let := t.charZero
  let i : qbar →ₐ[ℚ] L := IsAlgClosed.lift
  let f : qbar →ₐ[ℚ] ℂ := { t.comp i.toRingHom with commutes' := by simp }
  let σ := f.restrictNormal' qbar
  refine ⟨i.toRingHom.comp σ.symm.toRingHom, fun x => ?_⟩
  exact (f.restrictNormal_commutes qbar (σ.symm x)).symm.trans
    (congrArg qbar.val (σ.apply_symm_apply x))

/-- The unique copy of the algebraic numbers in L compatible with t. -/
def rootMap : qbar →+* L := (exists_rootMap t).choose

theorem rootMap_apply (x : qbar) : t (rootMap t x) = (x : ℂ) :=
  (exists_rootMap t).choose_spec x

/-- The root of unity with complex value exp(2πi/n). -/
def normalizedRoot (n : ℕ) [NeZero n] : KummerRoot n L :=
  (tateZeta n).map (rootMap t)

theorem normalizedRoot_apply (n : ℕ) [NeZero n] :
    t (normalizedRoot t n).ζ = Complex.exp (2 * Real.pi * Complex.I / n) := by
  rw [normalizedRoot, ζ_map, rootMap_apply, ζ_tateZeta, coe_tateRoot]

theorem lower_normalizedRoot {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    (normalizedRoot t n).lower h = normalizedRoot t m := by
  rw [normalizedRoot, ← map_lower, lower_tateZeta, normalizedRoot]

section Galois

variable {k : Type} [Field k] [Algebra k L] (ℓ : Nat.Primes)

/-- The cyclotomic character agrees with the one used in the specialization
theorem whenever the two automorphisms agree via the chosen embedding. -/
theorem cycQ_galCRes (σ : GalC) (τ : Gal(L/k)) (h : ∀ x, σ (t x) = t (τ x)) :
    cycQ ℓ (galCRes σ) = cyclo k L ℓ τ := by
  let := t.charZero
  refine cyclotomicCharacter_eq ℓ.val (rootMap t) (galCRes σ).toRingEquiv τ.toRingEquiv ?_
  intro x
  apply t.injective
  change t (rootMap t (galCRes σ x)) = t (τ (rootMap t x))
  rw [rootMap_apply, galCRes_coe, ← h, rootMap_apply]

theorem map_normalizedRoot (n : ℕ) (τ : Gal(L/k)) :
    (normalizedRoot t (ℓ.val ^ n)).map τ.toRingHom =
      (normalizedRoot t (ℓ.val ^ n)).twist
        (Units.map (PadicInt.toZModPow n).toMonoidHom (cyclo k L ℓ τ)) := by
  let := t.charZero
  exact KummerRoot.ext <| cyclotomicCharacter.spec ℓ.val τ.toRingEquiv _
    (normalizedRoot t (ℓ.val ^ n)).pow_eq_one

end Galois

end Roots

section Chern

variable (Y : SchFT L) (t : L →+* ℂ) (ℓ : Nat.Primes)

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cx.Hom.H CxSh.Hom.rg CxSh.sectionCx

/-- Integral first Chern class in the Tate coordinates determined by t. -/
def c1Z (M : Y.X.Line) : Et.cohomZ Y.X ℓ 2 where
  val n := ((normalizedRoot t (ℓ.val ^ n)).sp.pull Y.π).c1 M
  compat {m n} h := by
    have e := ((normalizedRoot t (ℓ.val ^ n)).sp.pull Y.π).c1_lower M (pow_dvd_pow ℓ.val h)
    rw [lower_pull, lower_sp, lower_normalizedRoot] at e
    exact e.symm

theorem c1Z_apply (M : Y.X.Line) (n : ℕ) :
    c1Z Y t ℓ M n = ((normalizedRoot t (ℓ.val ^ n)).sp.pull Y.π).c1 M := rfl

theorem c1Z_eq {M N : Y.X.Line} (h : M.Isomorphic N) : c1Z Y t ℓ M = c1Z Y t ℓ N :=
  ATower.Lim.ext fun n => KummerRoot.c1_eq ((normalizedRoot t (ℓ.val ^ n)).sp.pull Y.π) h

theorem c1Z_mul (M N : Y.X.Line) : c1Z Y t ℓ (M * N) = c1Z Y t ℓ M + c1Z Y t ℓ N :=
  ATower.Lim.ext fun n => KummerRoot.c1_mul ((normalizedRoot t (ℓ.val ^ n)).sp.pull Y.π) M N

theorem c1Z_pull {k : Type} [Field k] [Algebra k L] {Z : SchFT L} (f : Z.X ⟶ Y.X)
    (τ : Gal(L/k)) (hf : f ≫ Y.π = Z.π ≫ Sp.map τ.toRingHom) (M : Y.X.Line) :
    (cyclo k L ℓ τ).val • Et.pullZ ℓ 2 f (c1Z Y t ℓ M) = c1Z Z t ℓ (f.lineMap M) := by
  refine ATower.Lim.ext fun n => ?_
  let b := Units.map (PadicInt.toZModPow n).toMonoidHom (cyclo k L ℓ τ)
  change b.val • Et.pullH (ZMod (ℓ.val ^ n)) f 2 (c1Z Y t ℓ M n) = c1Z Z t ℓ (f.lineMap M) n
  rw [c1Z_apply, c1Z_apply, KummerRoot.pull_c1, ← KummerRoot.pull_comp, hf,
    KummerRoot.pull_comp, pull_sp, map_normalizedRoot, ← twist_sp, ← twist_pull,
    KummerRoot.c1_twist]
  change b.val • ((b⁻¹).val • (_ : Et.cohom (ZMod (ℓ.val ^ n)) Z.X 2)) = _
  rw [smul_smul, Units.mul_inv, one_smul]

/-- Rational first Chern class obtained from the integral Kummer tower. -/
def c1Q (M : Y.X.Line) : Et.cohomQ Y.X ℓ 2 :=
  (Et.tower Y.X ℓ 2).toRat (c1Z Y t ℓ M)

theorem c1Q_eq {M N : Y.X.Line} (h : M.Isomorphic N) : c1Q Y t ℓ M = c1Q Y t ℓ N :=
  congrArg (Et.tower Y.X ℓ 2).toRat (c1Z_eq Y t ℓ h)

theorem c1Q_mul (M N : Y.X.Line) : c1Q Y t ℓ (M * N) = c1Q Y t ℓ M + c1Q Y t ℓ N := by
  unfold c1Q
  rw [c1Z_mul, map_add]

theorem c1Q_pull {k : Type} [Field k] [Algebra k L] {Z : SchFT L} (f : Z.X ⟶ Y.X)
    (τ : Gal(L/k)) (hf : f ≫ Y.π = Z.π ≫ Sp.map τ.toRingHom) (M : Y.X.Line) :
    ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 f (c1Q Y t ℓ M) =
      c1Q Z t ℓ (f.lineMap M) := by
  unfold c1Q
  rw [Et.pullQ, ATower.Hom.rat_toRat,
    show ((cyclo k L ℓ τ).val : ℚ_[ℓ]) = algebraMap _ _ (cyclo k L ℓ τ).val from rfl,
    IsScalarTower.algebraMap_smul, ← map_smul]
  exact congrArg (Et.tower Z.X ℓ 2).toRat (c1Z_pull Y t ℓ (Z := Z) f τ hf M)

/-- Agreement with the integral coordinates used in the number-field case. -/
theorem c1Z_qbar (X : SchFT qbar) (M : X.X.Line) :
    c1Z X (algebraMap qbar ℂ) ℓ M = Tate.c1Z X ℓ M := by
  have hi : rootMap (algebraMap qbar ℂ) = RingHom.id qbar :=
    RingHom.ext fun x => (algebraMap qbar ℂ).injective (rootMap_apply _ x)
  refine ATower.Lim.ext fun n => ?_
  rw [c1Z_apply, normalizedRoot, hi, KummerRoot.map_id, Tate.c1Z_apply]

theorem c1Q_qbar (X : SchFT qbar) (M : X.X.Line) :
    c1Q X (algebraMap qbar ℂ) ℓ M = Tate.c1Q X ℓ M :=
  congrArg (Et.tower X.X ℓ 2).toRat (c1Z_qbar ℓ X M)

attribute [local implicit_reducible] SFT.forget
variable [ArtinKit] [Betti.AnRegular]

/-- Integral Artin comparison identifies Betti and Kummer first Chern classes. -/
theorem single_BETZ_c1 (M : Y.X.Line) :
    singleETZX (SFT.forget _) ℓ 2 Y
      ((single Y).BETZ (Sp.pt t) ℓ 2 ((singleB (Sp.pt t) ℤ 2 Y).symm (Y.c1 (Sp.pt t) M))) =
    c1Z Y t ℓ M := by
  refine ATower.Lim.ext fun n => (Arch.bijective_EB Y (Sp.pt t) (ℓ.val ^ n) 2).1 ?_
  erw [single_EB_BETZ, LinearEquiv.apply_symm_apply, c1Z_apply]
  symm
  refine KummerRoot.EB_c1 (normalizedRoot t (ℓ.val ^ n)) Y (Sp.pt t) ?_ M
  rw [Sp.toRingHom_pt, normalizedRoot_apply]

/-- Rational Artin comparison identifies Betti and Kummer first Chern classes. -/
theorem single_BET_c1 (M : Y.X.Line) :
    singleETX (SFT.forget _) ℓ 2 Y
      ((single Y).BET (Sp.pt t) ℓ 2
        ((single Y).castB (Sp.pt t) 2 ℤ ℚ ((singleB (Sp.pt t) ℤ 2 Y).symm (Y.c1 (Sp.pt t) M)))) =
    c1Q Y t ℓ M := by
  rw [BET_castB, singleETX_apply, ATower.Hom.rat_toRat, ← singleETZX_apply,
    single_BETZ_c1, c1Q]
  rfl

end Chern

end Tate.FieldBase

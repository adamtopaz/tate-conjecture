module

public import Tate.FieldDescent
import Tate.FieldOrbits

/-!
# Integral finite-orbit classes

The Tate twist is defined on the inverse limit of the Kummer towers
before extending coefficients to ℚℓ. Its finite-orbit submodule contains
all integral divisor classes. Finiteness follows from the conjugates of
projective maps, so the argument applies to torsion classes as well.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Deep

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]

section Action

variable (ℓ : Nat.Primes)

/-- Twisted Galois pullback on integral H² of the geometric fiber. -/
def rhoTwZ : Representation ℤ_[ℓ] (Gal(L/k)) (Et.cohomZ (bar X L).X ℓ 2) where
  toFun τ := (cyclo k L ℓ τ).val • Et.pullZ ℓ 2 (act X L τ)
  map_one' := by
    rw [map_one, Units.val_one, one_smul, act_one, Et.pullZ, Et.pullTower_id,
      ATower.Hom.id_lim]
    rfl
  map_mul' σ τ := by
    rw [map_mul, Units.val_mul, act_mul, Et.pullZ, Et.pullTower_comp, ATower.Hom.comp_lim]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.comp_apply,
      map_smul, smul_smul]
    rw [mul_comm]

theorem rhoTwZ_apply (τ : Gal(L/k)) (v) :
    rhoTwZ X L ℓ τ v = (cyclo k L ℓ τ).val • Et.pullZ ℓ 2 (act X L τ) v := rfl

/-- Rationalization intertwines the two twisted pullback actions. -/
theorem toRat_rhoTwZ (τ : Gal(L/k)) (v) :
    (Et.tower (bar X L).X ℓ 2).toRat (rhoTwZ X L ℓ τ v) =
      rhoTw X L ℓ τ ((Et.tower (bar X L).X ℓ 2).toRat v) := by
  rw [rhoTwZ_apply, map_smul, rhoTw_apply, Et.pullQ, ATower.Hom.rat_toRat,
    show ((cyclo k L ℓ τ).val : ℚ_[ℓ]) = algebraMap _ _ (cyclo k L ℓ τ).val from rfl,
    IsScalarTower.algebraMap_smul]

/-- Integral vectors fixed by a subgroup of finite index. -/
def potentialZ : Submodule ℤ_[ℓ] (Et.cohomZ (bar X L).X ℓ 2) where
  carrier := {v | (Set.range fun τ => rhoTwZ X L ℓ τ v).Finite}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    refine ((hv.prod hw).image fun z => z.1 + z.2).subset ?_
    rintro _ ⟨τ, rfl⟩
    exact ⟨(rhoTwZ X L ℓ τ v, rhoTwZ X L ℓ τ w), ⟨⟨τ, rfl⟩, ⟨τ, rfl⟩⟩,
      (map_add (rhoTwZ X L ℓ τ) v w).symm⟩
  smul_mem' a v hv := by
    refine (hv.image (a • ·)).subset ?_
    rintro _ ⟨τ, rfl⟩
    exact ⟨_, ⟨τ, rfl⟩, (map_smul (rhoTwZ X L ℓ τ) a v).symm⟩

theorem toRat_mem_potential {v} (hv : v ∈ potentialZ X L ℓ) :
    (Et.tower (bar X L).X ℓ 2).toRat v ∈ potential X L ℓ := by
  change (Set.range fun τ => rhoTwZ X L ℓ τ v).Finite at hv
  refine (hv.image (Et.tower (bar X L).X ℓ 2).toRat).subset ?_
  rintro _ ⟨τ, rfl⟩
  exact ⟨_, ⟨τ, rfl⟩, toRat_rhoTwZ X L ℓ τ v⟩

end Action

variable [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)

/-- Equivariance of the integral Kummer class in the chosen Tate coordinates. -/
theorem rhoTwZ_c1Z (τ : Gal(L/k)) (M : (bar X L).X.Line) :
    rhoTwZ X L ℓ τ (c1Z (bar X L) t ℓ M) =
      c1Z (bar X L) t ℓ ((act X L τ).lineMap M) :=
  c1Z_pull (bar X L) t ℓ (Z := bar X L) _ τ (act_π X L τ) M

/-- The ℤℓ-span of geometric first Chern classes. -/
def divisorSpanZ : Submodule ℤ_[ℓ] (Et.cohomZ (bar X L).X ℓ 2) :=
  Submodule.span ℤ_[ℓ] (Set.range (c1Z (bar X L) t ℓ))

variable [Algebra.IsAlgebraic k L] [IsQuasiProjective (bar X L).π]

/-- A line bundle class is the difference of two very ample classes,
each of which has a finite orbit already over ℤℓ. -/
theorem c1Z_mem_potentialZ (M : (bar X L).X.Line) :
    c1Z (bar X L) t ℓ M ∈ potentialZ X L ℓ := by
  have very {N : (bar X L).X.Line} (hN : N.IsVeryAmple (bar X L).π) :
      c1Z (bar X L) t ℓ N ∈ potentialZ X L ℓ := by
    obtain ⟨ι, _, f, _, e⟩ := hN
    rw [← c1Z_eq _ _ _ e]
    let C := fun g : (bar X L).X ⟶ PSpace ι => c1Z (bar X L) t ℓ (g.lineMap (PSpace.O1 ι))
    refine ((finite_projective_orbit X L f).image C).subset ?_
    rintro _ ⟨τ, rfl⟩
    refine ⟨_, ⟨τ, rfl⟩, ?_⟩
    beta_reduce
    rw [rhoTwZ_c1Z, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap]
  obtain ⟨H, hH⟩ := IsQuasiProjective.exists_isAmple (bar X L).π
  obtain ⟨n, h₁, h₂⟩ := ((hH.eventually_isVeryAmple_mul M (bar X L).π).and
    (hH.eventually_isVeryAmple (bar X L).π)).exists
  simpa only [c1Z_mul, add_sub_cancel_left] using
    (potentialZ X L ℓ).sub_mem (very h₁) (very h₂)

/-- The integral algebraic classes have finite Galois orbit. -/
theorem divisorSpanZ_le_potentialZ : divisorSpanZ X L t ℓ ≤ potentialZ X L ℓ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, rfl⟩
  exact c1Z_mem_potentialZ X L t ℓ M

end Tate.FieldBase

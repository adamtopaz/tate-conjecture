module

public import Tate.ChernSaturation
public import Tate.IntegralAction
public import Tate.Unique

/-!
# Integral geometric Tate for divisors in characteristic zero

The integral geometric statement follows from rational Tate by saturation
of the Betti divisor classes. In the projective case the Kummer isomorphism
is equivariant and identifies the integral invariant modules. Its domain is
formed from the geometric Néron–Severi group. Descent of invariant classes
to divisors over the ground field was proved only with rational coefficients.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Cell PeriodRelations.Picard MumfordTate MumfordTate.Spec
open scoped TensorProduct

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  [CharZero k] [Algebra.EssFiniteType ℚ k] [Algebra.IsAlgebraic k L]
  [Smooth X.π] [ArchTateTheory] [ArtinKit] [EtTate] [Betti.AnRegular]
  [ChernLaws] [Analytic.Connectivity] [Algebraization]

section Projective

variable [IsProjective X.π] [Geo.HodgeComparison]

/-- Integral geometric Tate in the projective case. -/
theorem geometric_integral_of_specialization (sp : Specialization) :
    potentialZ X L ℓ = divisorSpanZ X L t ℓ := by
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have := IsProjective.isQuasiProjective (bar X L).π
  exact geometric_integral_of_rational X L t ℓ (geometric_of_specialization X L t ℓ sp)

variable [Kernels]

/-- The geometric integral cycle isomorphism on the Néron–Severi group. -/
def nsEquivPotentialZ (sp : Specialization) :
    ℤ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ :=
  (LinearEquiv.ofInjective _ (nsCycleZ_injective X L t ℓ)).trans
    (LinearEquiv.ofEq _ _ ((range_nsCycleZ X L t ℓ).trans
      (geometric_integral_of_specialization X L t ℓ sp).symm))

theorem nsEquivPotentialZ_apply (sp : Specialization) (x : ℤ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    (nsEquivPotentialZ X L t ℓ sp x).val = nsCycleZ X L t ℓ x := rfl

theorem nsEquivPotentialZ_equivariant (sp : Specialization) (τ : Gal(L/k))
    (x : ℤ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    (nsEquivPotentialZ X L t ℓ sp (nsActionZ X L t ℓ τ x)).val =
      rhoTwZ X L ℓ τ (nsEquivPotentialZ X L t ℓ sp x).val :=
  nsCycleZ_equivariant X L t ℓ τ x

theorem existsUnique_nsEquivPotentialZ (sp : Specialization) :
    ∃! e : ℤ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clNS (bar X L) M)).val = c1Z (bar X L) t ℓ M := by
  refine existsUnique_tensorEquiv (clNS_surjective (bar X L)) (nsEquivPotentialZ X L t ℓ sp) ?_
  intro M
  rw [nsEquivPotentialZ_apply, nsCycleZ_clNS, one_smul]

/-- Fixed integral étale classes correspond to fixed geometric NS vectors. -/
def nsEquivInvariantsZ_of_specialization (sp : Specialization) :
    Representation.invariants (nsActionZ X L t ℓ) ≃ₗ[ℤ_[ℓ]]
      Representation.invariants (rhoTwZ X L ℓ) :=
  nsEquivInvariantsZ X L t ℓ (geometric_integral_of_specialization X L t ℓ sp)

theorem nsEquivInvariantsZ_of_specialization_apply (sp : Specialization)
    (x : Representation.invariants (nsActionZ X L t ℓ)) :
    (nsEquivInvariantsZ_of_specialization X L t ℓ sp x).val = nsCycleZ X L t ℓ x.val := rfl

end Projective

section QuasiProjective

variable [IsQuasiProjective X.π] [Geo.Mixed] [Betti.Poincare] [KunB] [Cube.BettiPair] [Resolution]

/-- Integral geometric Tate for smooth quasi-projective schemes. -/
theorem geometric_integral_open_of_specialization (sp : Specialization) :
    potentialZ X L ℓ = divisorSpanZ X L t ℓ := by
  have : IsQuasiProjective (bar X L).π :=
    MorphismProperty.of_isPullback (cart X L).pb inferInstance
  exact geometric_integral_of_rational X L t ℓ (geometric_open_of_specialization L t ℓ X sp)

variable [Kernels]

/-- Pic modulo the maximal divisible subgroup realizes the integral classes. -/
def picQEquivPotentialZ (sp : Specialization) :
    ℤ_[ℓ] ⊗[ℤ] PicQ (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ :=
  (LinearEquiv.ofInjective _ (picQCycleZ_injective (bar X L) t ℓ)).trans
    (LinearEquiv.ofEq _ _ ((range_picQCycleZ (bar X L) t ℓ).trans
      (geometric_integral_open_of_specialization X L t ℓ sp).symm))

theorem picQEquivPotentialZ_apply (sp : Specialization) (x : ℤ_[ℓ] ⊗[ℤ] PicQ (bar X L)) :
    (picQEquivPotentialZ X L t ℓ sp x).val = picQCycleZ (bar X L) t ℓ x := rfl

theorem existsUnique_picQEquivPotentialZ (sp : Specialization) :
    ∃! e : ℤ_[ℓ] ⊗[ℤ] PicQ (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clQ (bar X L) M)).val = c1Z (bar X L) t ℓ M := by
  refine existsUnique_tensorEquiv (clQ_surjective (bar X L)) (picQEquivPotentialZ X L t ℓ sp) ?_
  intro M
  rw [picQEquivPotentialZ_apply, picQCycleZ_clQ, one_smul]

end QuasiProjective
end Tate.FieldBase

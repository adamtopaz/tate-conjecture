module

public import Tate.IntegralNeron
public import Tate.IntegralOrbit
public import Tate.Saturation
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Hilbert90

/-!
# Saturation of the integral ℓ-adic divisor classes

Kummer theory and comparison give division of integral Betti Chern classes.
Their image is therefore a saturated subgroup. We detect its scalar extension
along ℤℓ → ℚℓ and transport the result through integral Artin comparison.
This works even if H² has ℓ-primary torsion.
-/

public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Deep PeriodRelations.Picard
open scoped TensorProduct

private theorem mem_span_iff {B R D I : Type*} [AddCommGroup B] [CommRing R]
    [AddCommGroup D] [Module R D] (c : I → B) (e : R ⊗[ℤ] B ≃ₗ[R] D)
    (d : I → D) (h : ∀ i, e (1 ⊗ₜ[ℤ] c i) = d i) (x : R ⊗[ℤ] B) :
    e x ∈ Submodule.span R (Set.range d) ↔
      x ∈ (Submodule.span ℤ (Set.range c)).baseChange R := by
  have he : Submodule.map e.toLinearMap ((Submodule.span ℤ (Set.range c)).baseChange R) =
      Submodule.span R (Set.range d) := by
    rw [Submodule.baseChange_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    exact congrArg (fun f => Submodule.span R (Set.range f)) (funext h)
  rw [← he, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

variable {L : Type} [Field L] [IsAlgClosed L] (Y : SchFT L)
  (t : L →+* ℂ) (ℓ : Nat.Primes) [ArtinKit] [Betti.AnRegular] [ChernLaws]

/-- The integral Betti span of geometric divisor classes is saturated. -/
theorem saturated_c1 :
    Saturated (Submodule.span ℤ (Set.range (Y.c1 (Sp.pt t)))) := by
  let D : AddSubgroup (Betti.cohom ℤ (Y.pt (Sp.pt t)) 2) :=
    { carrier := Set.range (Y.c1 (Sp.pt t))
      zero_mem' := ⟨1, Y.c1_one (Sp.pt t)⟩
      add_mem' := by
        rintro _ _ ⟨M, rfl⟩ ⟨N, rfl⟩
        exact ⟨M * N, Y.c1_mul (Sp.pt t) M N⟩
      neg_mem' := by
        rintro _ ⟨M, rfl⟩
        exact ⟨M⁻¹, Y.c1_inv (Sp.pt t) M⟩ }
  have hd : Submodule.span ℤ (Set.range (Y.c1 (Sp.pt t))) ≤ D.toIntSubmodule :=
    Submodule.span_le.mpr (fun _ hx => hx)
  intro n hn x hx
  have : NeZero n := ⟨hn⟩
  obtain ⟨M, hm⟩ := hd hx
  obtain ⟨N, _, hN⟩ := c1_division Y (Sp.pt t) n M x hm
  exact Submodule.subset_span ⟨N, hN⟩

/-- Integral algebraicity can be detected after rationalization. -/
theorem toRat_mem_divisorSpan_iff (v : Et.cohomZ Y.X ℓ 2) :
    (Et.tower Y.X ℓ 2).toRat v ∈ Submodule.span ℚ_[ℓ] (Set.range (c1Q Y t ℓ)) ↔
      v ∈ Submodule.span ℤ_[ℓ] (Set.range (c1Z Y t ℓ)) := by
  obtain ⟨x, rfl⟩ := (integralBettiEtZ Y t ℓ).surjective v
  have hq : ∀ M, integralBettiEt Y t ℓ (1 ⊗ₜ[ℤ] Y.c1 (Sp.pt t) M) = c1Q Y t ℓ M := by
    intro M
    unfold c1Q
    rw [← integralBettiEtZ_c1, toRat_integralBettiEtZ, LinearMap.rTensor_tmul]
    change _ = integralBettiEt Y t ℓ (algebraMap ℤ_[ℓ] ℚ_[ℓ] 1 ⊗ₜ[ℤ] _)
    rw [map_one]
  rw [toRat_integralBettiEtZ, mem_span_iff _ _ _ hq,
    mem_span_iff _ _ _ (integralBettiEtZ_c1 Y t ℓ)]
  apply (saturated_c1 Y t).mem_baseChange_iff
  exact IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]

section Integral

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] [Algebra.IsAlgebraic k L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  [IsQuasiProjective (bar X L).π]

/-- The rational geometric Tate equality implies its integral form.
The implication from algebraic to finite orbit is checked before rationalization. -/
theorem geometric_integral_of_rational
    (h : potential X L ℓ = divisorSpan X L t ℓ) :
    potentialZ X L ℓ = divisorSpanZ X L t ℓ := by
  refine le_antisymm ?_ (divisorSpanZ_le_potentialZ X L t ℓ)
  intro v hv
  exact (toRat_mem_divisorSpan_iff (bar X L) t ℓ v).mp
    (h.le (toRat_mem_potential X L ℓ hv))

end Integral

end Tate.FieldBase

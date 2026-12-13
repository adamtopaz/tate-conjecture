module

public import Tate.NeronAction
public import Tate.IntegralOrbit
public import Tate.IntegralNeron

/-!
# Integral Galois invariants of the geometric divisor cycle map

The action on the geometric Néron–Severi group extends to ℤℓ. The integral
Kummer formula on line bundles gives equivariance of the cycle map.
Injectivity then lets us detect fixed classes on its image. If this image
is the finite-orbit submodule, the cycle map identifies the two invariant
submodules. This argument concerns geometric classes fixed by Galois and
requires no integral descent of line bundles.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local PeriodRelations.Picard
open scoped TensorProduct

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]

theorem invariants_le_potentialZ (ℓ : Nat.Primes) :
    Representation.invariants (rhoTwZ X L ℓ) ≤ potentialZ X L ℓ := by
  intro v hv
  refine (Set.finite_singleton v).subset ?_
  rintro _ ⟨τ, rfl⟩
  exact hv τ

variable [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  [Smooth X.π] [IsProjective X.π] [Kernels]

/-- The integral ℓ-adic action obtained by scalar extension of pullback on NS. -/
def nsActionZ : Representation ℤ_[ℓ] (Gal(L/k)) (ℤ_[ℓ] ⊗[ℤ] NS (bar X L)) :=
  (Module.End.baseChangeHom ℤ ℤ_[ℓ] _).toMonoidHom'.comp (nsIntegralAction X L t)

theorem nsActionZ_independent (u : L →+* ℂ) : nsActionZ X L t ℓ = nsActionZ X L u ℓ := rfl

theorem nsActionZ_tmul (τ : Gal(L/k)) (a : ℤ_[ℓ]) (x : NS (bar X L)) :
    nsActionZ X L t ℓ τ (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] nsPull X L t τ x := rfl

theorem nsActionZ_clNS (τ : Gal(L/k)) (a : ℤ_[ℓ]) (M : (bar X L).X.Line) :
    nsActionZ X L t ℓ τ (a ⊗ₜ[ℤ] clNS (bar X L) M) =
      a ⊗ₜ[ℤ] clNS (bar X L) ((act X L τ).lineMap M) := rfl

variable [ArtinKit] [ChernLaws] [Betti.AnRegular]

/-- Integral equivariance, including the ℓ-primary torsion in NS. -/
theorem nsCycleZ_equivariant (τ : Gal(L/k)) (x : ℤ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    nsCycleZ X L t ℓ (nsActionZ X L t ℓ τ x) =
      rhoTwZ X L ℓ τ (nsCycleZ X L t ℓ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨M, rfl⟩ := clNS_surjective (bar X L) y
    rw [nsActionZ_clNS, nsCycleZ_clNS, nsCycleZ_clNS, map_smul, rhoTwZ_c1Z]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

theorem nsCycleZ_mem_invariants_iff (x : ℤ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    nsCycleZ X L t ℓ x ∈ Representation.invariants (rhoTwZ X L ℓ) ↔
      x ∈ Representation.invariants (nsActionZ X L t ℓ) := by
  rw [Representation.mem_invariants, Representation.mem_invariants]
  exact forall_congr' fun τ => by
    rw [← nsCycleZ_equivariant, (nsCycleZ_injective X L t ℓ).eq_iff]

/-- The image of the invariant NS classes is the fixed part of the
integral geometric divisor span. -/
theorem range_nsCycleZ_invariants :
    LinearMap.range ((nsCycleZ X L t ℓ).domRestrict
      (Representation.invariants (nsActionZ X L t ℓ))) =
    divisorSpanZ X L t ℓ ⊓ Representation.invariants (rhoTwZ X L ℓ) := by
  have hr : LinearMap.range (nsCycleZ X L t ℓ) = divisorSpanZ X L t ℓ :=
    range_nsCycleZ X L t ℓ
  rw [← hr]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.val, rfl⟩, (nsCycleZ_mem_invariants_iff X L t ℓ x.val).mpr x.prop⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x, (nsCycleZ_mem_invariants_iff X L t ℓ x).mp hx⟩, rfl⟩

variable (h : potentialZ X L ℓ = divisorSpanZ X L t ℓ)

/-- Restrict integral geometric Tate to Galois invariants. -/
def nsEquivInvariantsZ :
    Representation.invariants (nsActionZ X L t ℓ) ≃ₗ[ℤ_[ℓ]]
      Representation.invariants (rhoTwZ X L ℓ) :=
  (LinearEquiv.ofInjective ((nsCycleZ X L t ℓ).domRestrict _)
    ((nsCycleZ_injective X L t ℓ).comp (Submodule.injective_subtype _))).trans
    (LinearEquiv.ofEq _ _ (by
      rw [range_nsCycleZ_invariants, ← h, inf_eq_right.mpr (invariants_le_potentialZ X L ℓ)]))

theorem nsEquivInvariantsZ_apply (x : Representation.invariants (nsActionZ X L t ℓ)) :
    (nsEquivInvariantsZ X L t ℓ h x).val = nsCycleZ X L t ℓ x.val := rfl

end Tate.FieldBase

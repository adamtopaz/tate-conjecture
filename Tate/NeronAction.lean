module

public import Tate.Neron
public import Mathlib.RepresentationTheory.Invariants

/-!
# Equivariance of the geometric divisor cycle map

We descend pullback of line bundles along each automorphism of the
geometric fiber to the integral Néron–Severi group. The embedding into ℂ
is used only in the proof that pullback preserves algebraic equivalence.
Extending scalars gives the representation on ℚℓ ⊗[ℤ] NS. Its comparison
with the Tate-twisted action follows from the Kummer formula on line bundles.

Norm descent identifies the fixed subspace of the source with the span
of ground-field divisor classes. Specialization then identifies that span
with all fixed vectors in H²(1).
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local PeriodRelations.Picard MumfordTate MumfordTate.Spec
open scoped TensorProduct

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] (t : L →+* ℂ) [Smooth X.π] [IsProjective X.π] [Kernels]

include t in
/-- The maximal divisible subgroup is functorial for every homomorphism
of abelian groups. On this geometric fiber it equals algebraic equivalence. -/
theorem picPull_algTrivial (τ : Gal(L/k)) :
    algTrivial (bar X L) ≤
      (algTrivial (bar X L)).comap (picPull (act X L τ)) := by
  have : Smooth (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  rw [Kernels.projective (bar X L) (Sp.pt t)]
  exact maxDiv_preserved _

/-- Pullback on the integral Néron–Severi group. -/
def nsPull (τ : Gal(L/k)) : Module.End ℤ (NS (bar X L)) :=
  (QuotientAddGroup.map _ _ (picPull (act X L τ))
    (picPull_algTrivial X L t τ)).toIntLinearMap

theorem nsPull_clNS (τ : Gal(L/k)) (M : (bar X L).X.Line) :
    nsPull X L t τ (clNS (bar X L) M) = clNS (bar X L) ((act X L τ).lineMap M) := rfl

/-- The Galois action before scalar extension. -/
def nsIntegralAction : Gal(L/k) →* Module.End ℤ (NS (bar X L)) where
  toFun := nsPull X L t
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨M, rfl⟩ := clNS_surjective (bar X L) x
    rw [nsPull_clNS, act_one, Scheme.Hom.id_lineMap]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    obtain ⟨M, rfl⟩ := clNS_surjective (bar X L) x
    rw [Module.End.mul_apply, nsPull_clNS, nsPull_clNS, nsPull_clNS,
      act_mul, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]

variable (ℓ : Nat.Primes)

/-- The ℓ-adic scalar extension of the integral pullback action. -/
def nsAction : Gal(L/k) →* Module.End ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ] NS (bar X L)) :=
  (Module.End.baseChangeHom ℤ ℚ_[ℓ] _).toMonoidHom'.comp (nsIntegralAction X L t)

theorem nsAction_independent (u : L →+* ℂ) : nsAction X L t ℓ = nsAction X L u ℓ := rfl

theorem nsAction_tmul (τ : Gal(L/k)) (a : ℚ_[ℓ]) (x : NS (bar X L)) :
    nsAction X L t ℓ τ (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] nsPull X L t τ x := rfl

theorem nsAction_clNS (τ : Gal(L/k)) (a : ℚ_[ℓ]) (M : (bar X L).X.Line) :
    nsAction X L t ℓ τ (a ⊗ₜ[ℤ] clNS (bar X L) M) =
      a ⊗ₜ[ℤ] clNS (bar X L) ((act X L τ).lineMap M) := rfl

variable [ArtinKit] [ChernLaws] [Betti.AnRegular]

/-- The geometric cycle map intertwines pullback on NS and the
cyclotomic twist of the Galois action on étale cohomology. -/
theorem nsCycle_equivariant (τ : Gal(L/k)) (x : ℚ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    nsCycle X L t ℓ (nsAction X L t ℓ τ x) = rhoTw X L ℓ τ (nsCycle X L t ℓ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨M, rfl⟩ := clNS_surjective (bar X L) y
    rw [nsAction_clNS, nsCycle_clNS, nsCycle_clNS, map_smul, rhoTw_c1Q]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Algebra.IsAlgebraic k L]

/-- A geometric NS vector is fixed exactly when its realization lies in
the ℚℓ-span of divisor classes coming from the ground field. -/
theorem nsCycle_mem_groundSpan_iff (x : ℚ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    nsCycle X L t ℓ x ∈ groundSpan X L t ℓ ↔ ∀ τ, nsAction X L t ℓ τ x = x := by
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have := IsProjective.isQuasiProjective (bar X L).π
  have hx : nsCycle X L t ℓ x ∈ divisorSpan X L t ℓ :=
    range_nsCycle X L t ℓ ▸ LinearMap.mem_range_self _ x
  rw [ground_iff, and_iff_right hx]
  exact forall_congr' fun τ => by
    rw [← nsCycle_equivariant, (nsCycle_injective X L t ℓ).eq_iff]

theorem range_nsCycle_invariants :
    LinearMap.range ((nsCycle X L t ℓ).domRestrict
      (Representation.invariants (nsAction X L t ℓ))) = groundSpan X L t ℓ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (nsCycle_mem_groundSpan_iff X L t ℓ x.val).mpr x.prop
  · intro y hy
    have h := groundSpan_le X L t ℓ hy
    rw [← range_nsCycle] at h
    obtain ⟨x, rfl⟩ := h
    exact ⟨⟨x, (nsCycle_mem_groundSpan_iff X L t ℓ x).mp hy⟩, rfl⟩

/-- Norm descent on the invariant part of the geometric Néron–Severi space. -/
def nsEquivGround :
    Representation.invariants (nsAction X L t ℓ) ≃ₗ[ℚ_[ℓ]] groundSpan X L t ℓ :=
  (LinearEquiv.ofInjective ((nsCycle X L t ℓ).domRestrict _)
    ((nsCycle_injective X L t ℓ).comp (Submodule.injective_subtype _))).trans
    (LinearEquiv.ofEq _ _ (range_nsCycle_invariants X L t ℓ))

variable [CharZero k] [Algebra.EssFiniteType ℚ k]
  [ArchTateTheory] [EtTate] [Geo.HodgeComparison] [Analytic.Connectivity] [Algebraization]

theorem nsEquivPotential_equivariant (sp : Specialization) (τ : Gal(L/k))
    (x : ℚ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    (nsEquivPotential X L t ℓ sp (nsAction X L t ℓ τ x)).val =
      rhoTw X L ℓ τ (nsEquivPotential X L t ℓ sp x).val :=
  nsCycle_equivariant X L t ℓ τ x

/-- Arithmetic Tate for divisors as a linear equivalence of invariant spaces. -/
def nsEquivInvariants (sp : Specialization) :
    Representation.invariants (nsAction X L t ℓ) ≃ₗ[ℚ_[ℓ]]
      Representation.invariants (rhoTw X L ℓ) :=
  (nsEquivGround X L t ℓ).trans (LinearEquiv.ofEq _ _
    (Submodule.ext fun v => arithmetic_of_specialization X L t ℓ sp v))

theorem nsEquivInvariants_apply (sp : Specialization)
    (x : Representation.invariants (nsAction X L t ℓ)) :
    (nsEquivInvariants X L t ℓ sp x).val = nsCycle X L t ℓ x.val := rfl

end Tate.FieldBase

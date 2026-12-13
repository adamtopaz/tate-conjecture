module

public import Tate.Divisors
public import Tate.Geometry
public import Tate.FiniteFix

/-!
# Fixed classes from the geometric Néron–Severi group

We give the two Galois representations and the two cycle maps with their
ordinary mathematical parameters. The action on NS has no embedding parameter.
Only the coordinates on the Tate line in étale cohomology use an embedding.

For smooth quasi-projective schemes we also identify finite orbits with
fixation over a finite extension and with openness of the stabilizer.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Arith.Local PeriodRelations.Picard
open scoped TensorProduct

local instance : Kernels := Inputs.kernels
local instance : ArtinKit := Inputs.artin
local instance : ChernLaws := Inputs.chern
local instance : Betti.AnRegular := Inputs.regular

variable {k : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℚ k]
  (X : SchFT k) (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
  [Algebra.IsAlgebraic k L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  [Smooth X.π]

section Projective

variable [IsProjective X.π]

/-- The Galois action on NS of the geometric fiber by pullback. -/
def galoisNS : Representation ℤ (Gal(L/k)) (NS (bar X L)) :=
  nsIntegralAction X L (Classical.choice (exists_complex_embedding (k := k) L))

theorem galoisNS_clNS (τ : Gal(L/k)) (M : (bar X L).X.Line) :
    galoisNS X L τ (clNS (bar X L) M) = clNS (bar X L) ((act X L τ).lineMap M) := rfl

/-- Scalar extension of pullback on NS to the coefficient ring. -/
def galoisNSBase (R : Type) [CommRing R] :
    Representation R (Gal(L/k)) (R ⊗[ℤ] NS (bar X L)) :=
  (Module.End.baseChangeHom ℤ R _).toMonoidHom'.comp (galoisNS X L)

theorem galoisNSBase_tmul (R : Type) [CommRing R] (τ : Gal(L/k))
    (a : R) (x : NS (bar X L)) :
    galoisNSBase X L R τ (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] galoisNS X L τ x := rfl

/-- Rational cycle class on the geometric Néron–Severi group. -/
def cycleQ : ℚ_[ℓ] ⊗[ℤ] NS (bar X L) →ₗ[ℚ_[ℓ]] Et.cohomQ (bar X L).X ℓ 2 :=
  nsCycle X L t ℓ

/-- Integral cycle class on the geometric Néron–Severi group. -/
def cycleZ : ℤ_[ℓ] ⊗[ℤ] NS (bar X L) →ₗ[ℤ_[ℓ]] Et.cohomZ (bar X L).X ℓ 2 :=
  nsCycleZ X L t ℓ

omit [CharZero k] [Algebra.EssFiniteType ℚ k] [Algebra.IsAlgebraic k L] in
theorem cycleQ_clNS (a : ℚ_[ℓ]) (M : (bar X L).X.Line) :
    cycleQ X L t ℓ (a ⊗ₜ[ℤ] clNS (bar X L) M) = a • c1Q (bar X L) t ℓ M :=
  nsCycle_clNS X L t ℓ a M

omit [CharZero k] [Algebra.EssFiniteType ℚ k] [Algebra.IsAlgebraic k L] in
theorem cycleZ_clNS (a : ℤ_[ℓ]) (M : (bar X L).X.Line) :
    cycleZ X L t ℓ (a ⊗ₜ[ℤ] clNS (bar X L) M) = a • c1Z (bar X L) t ℓ M :=
  nsCycleZ_clNS X L t ℓ a M

theorem cycleQ_equivariant (τ : Gal(L/k)) (x : ℚ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    cycleQ X L t ℓ (galoisNSBase X L ℚ_[ℓ] τ x) = rhoTw X L ℓ τ (cycleQ X L t ℓ x) :=
  nsCycle_equivariant X L t ℓ τ x

theorem cycleZ_equivariant (τ : Gal(L/k)) (x : ℤ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    cycleZ X L t ℓ (galoisNSBase X L ℤ_[ℓ] τ x) = rhoTwZ X L ℓ τ (cycleZ X L t ℓ x) :=
  nsCycleZ_equivariant X L t ℓ τ x

theorem cycleQ_exact :
    Function.Injective (cycleQ X L t ℓ) ∧ LinearMap.range (cycleQ X L t ℓ) = potential X L ℓ :=
  ⟨nsCycle_injective X L t ℓ, (range_nsCycle X L t ℓ).trans (geometric X L t ℓ).symm⟩

theorem cycleZ_exact :
    Function.Injective (cycleZ X L t ℓ) ∧ LinearMap.range (cycleZ X L t ℓ) = potentialZ X L ℓ :=
  ⟨nsCycleZ_injective X L t ℓ, (range_nsCycleZ X L t ℓ).trans (geometric_integral X L t ℓ).symm⟩

/-- Rational Galois-fixed classes, via norm descent. -/
def fixedQ :
    Representation.invariants (galoisNSBase X L ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]]
      Representation.invariants (rhoTw X L ℓ) :=
  (nsEquivGround X L t ℓ).trans
    (LinearEquiv.ofEq _ _ (Submodule.ext fun v => arithmetic X L t ℓ v))

theorem fixedQ_apply (x : Representation.invariants (galoisNSBase X L ℚ_[ℓ])) :
    (fixedQ X L t ℓ x).val = cycleQ X L t ℓ x.val := rfl

/-- Integral Galois-fixed classes. The source is the invariant submodule
of geometric NS after extending scalars to ℤℓ. -/
def fixedZ :
    Representation.invariants (galoisNSBase X L ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]]
      Representation.invariants (rhoTwZ X L ℓ) :=
  nsEquivInvariantsZ X L t ℓ (geometric_integral X L t ℓ)

theorem fixedZ_apply (x : Representation.invariants (galoisNSBase X L ℤ_[ℓ])) :
    (fixedZ X L t ℓ x).val = cycleZ X L t ℓ x.val := rfl

end Projective

variable [IsQuasiProjective X.π]

/-- A rational Tate class is fixed over some finite intermediate field. -/
theorem finite_orbit_iff_finite_fix (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ potential X L ℓ ↔
      ∃ E : IntermediateField k L, FiniteDimensional k E ∧
        ∀ σ ∈ E.fixingSubgroup, rhoTw X L ℓ σ v = v := by
  have : IsQuasiProjective (bar X L).π :=
    MorphismProperty.of_isPullback (cart X L).pb inferInstance
  obtain ⟨u⟩ := exists_complex_embedding (k := k) L
  exact mem_potential_iff_exists_finite_fix X L u ℓ (geometric_open X L u ℓ) v

/-- The finite-extension criterion holds integrally, including torsion. -/
theorem finite_orbit_iff_finite_fix_integral (v : Et.cohomZ (bar X L).X ℓ 2) :
    v ∈ potentialZ X L ℓ ↔
      ∃ E : IntermediateField k L, FiniteDimensional k E ∧
        ∀ σ ∈ E.fixingSubgroup, rhoTwZ X L ℓ σ v = v := by
  have : IsQuasiProjective (bar X L).π :=
    MorphismProperty.of_isPullback (cart X L).pb inferInstance
  obtain ⟨u⟩ := exists_complex_embedding (k := k) L
  exact mem_potentialZ_iff_exists_finite_fix X L u ℓ (geometric_integral_open X L u ℓ) v

theorem finite_orbit_iff_open (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ potential X L ℓ ↔ IsOpen {σ : Gal(L/k) | rhoTw X L ℓ σ v = v} :=
  (finite_orbit_iff_finite_fix X L ℓ v).trans
    (isOpen_stabilizer_iff_exists_finite_fix _ _).symm

theorem finite_orbit_iff_open_integral (v : Et.cohomZ (bar X L).X ℓ 2) :
    v ∈ potentialZ X L ℓ ↔ IsOpen {σ : Gal(L/k) | rhoTwZ X L ℓ σ v = v} :=
  (finite_orbit_iff_finite_fix_integral X L ℓ v).trans
    (isOpen_stabilizer_iff_exists_finite_fix _ _).symm

end Tate.FieldBase

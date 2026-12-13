module

public import Tate.OpenPicard

/-!
# Characterization of the divisor equivalences by the Kummer class

Every element of either divisor quotient is represented by a line bundle.
Thus prescribing the image of each such class with coefficient one determines
an equivalence on the full tensor product. The uniqueness argument works over
any commutative coefficient ring, including the ℓ-adic integers.
-/

public section

namespace Tate

open scoped TensorProduct

section Generators

variable {R A V ι : Type*} [CommRing R] [AddCommGroup A] [AddCommMonoid V]
  [Module R V] {q : ι → A}

/-- Equivalences on an extension of scalars agree if they agree on the
classes with coefficient one from a surjective family of representatives. -/
theorem tensorEquiv_ext_of_surjective (hq : Function.Surjective q)
    {e f : R ⊗[ℤ] A ≃ₗ[R] V} (h : ∀ i, e (1 ⊗ₜ[ℤ] q i) = f (1 ⊗ₜ[ℤ] q i)) :
    e = f := by
  apply LinearEquiv.toLinearMap_injective
  apply (TensorProduct.isBaseChange ℤ A R).algHom_ext
  intro a
  obtain ⟨i, rfl⟩ := hq a
  exact h i

/-- An equivalence into a submodule is determined by the values of its
generators in the ambient module. -/
theorem existsUnique_tensorEquiv (hq : Function.Surjective q)
    {P : Submodule R V} {c : ι → V} (e : R ⊗[ℤ] A ≃ₗ[R] P)
    (he : ∀ i, (e (1 ⊗ₜ[ℤ] q i)).val = c i) :
    ∃! f : R ⊗[ℤ] A ≃ₗ[R] P, ∀ i, (f (1 ⊗ₜ[ℤ] q i)).val = c i :=
  ⟨e, he, fun _ hf => tensorEquiv_ext_of_surjective hq fun i =>
    Subtype.ext ((hf i).trans (he i).symm)⟩

end Generators

namespace FieldBase

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Cell PeriodRelations.Picard MumfordTate MumfordTate.Spec

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  [CharZero k] [Algebra.EssFiniteType ℚ k] [Algebra.IsAlgebraic k L]
  [Smooth X.π] [ArchTateTheory] [ArtinKit] [EtTate] [Betti.AnRegular]
  [ChernLaws] [Kernels] [Analytic.Connectivity] [Algebraization]

/-- The unique realization of geometric Néron–Severi classes as potential
Tate classes sending line bundles to their Kummer classes. -/
theorem existsUnique_nsEquivPotential [IsProjective X.π] [Geo.HodgeComparison]
    (sp : Specialization) :
    ∃! e : ℚ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℚ_[ℓ]] potential X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clNS (bar X L) M)).val = c1Q (bar X L) t ℓ M := by
  refine existsUnique_tensorEquiv (clNS_surjective (bar X L)) (nsEquivPotential X L t ℓ sp) ?_
  intro M
  rw [nsEquivPotential_clNS, one_smul]

/-- For smooth quasi-projective X the same condition characterizes the
realization of Pic modulo its maximal divisible subgroup. -/
theorem existsUnique_picQEquivPotential [IsQuasiProjective X.π] [Geo.Mixed]
    [Betti.Poincare] [KunB] [Cube.BettiPair] [Resolution] (sp : Specialization) :
    ∃! e : ℚ_[ℓ] ⊗[ℤ] PicQ (bar X L) ≃ₗ[ℚ_[ℓ]] potential X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clQ (bar X L) M)).val = c1Q (bar X L) t ℓ M := by
  refine existsUnique_tensorEquiv (clQ_surjective (bar X L)) (picQEquivPotential X L t ℓ sp) ?_
  intro M
  rw [picQEquivPotential_clQ, one_smul]

end FieldBase
end Tate

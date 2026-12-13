module

import Tate.Fixed

/-!
# Check the conclusions without the span or representation abbreviations

No comparison or geometric instances are installed here. We test the
conclusions against the explicit Galois action, the groups of line bundles
and the first Chern class in each degree of the Kummer tower.
-/

noncomputable section
namespace CheckDivisors

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Deep KummerRoot Tate.FieldBase

variable {k : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℚ k]
  (X : SchFT k) (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
  [Algebra.IsAlgebraic k L] (t : L →+* ℂ) (ℓ : Nat.Primes)

include k in
example : Nonempty (L →+* ℂ) :=
  exists_complex_embedding (k := k) L

example (M : (bar X L).X.Line) (n : ℕ) :
    c1Z (bar X L) t ℓ M n =
      ((normalizedRoot t (ℓ.val ^ n)).sp.pull (bar X L).π).c1 M := rfl

example (M : (bar X L).X.Line) :
    c1Q (bar X L) t ℓ M =
      (Et.tower (bar X L).X ℓ 2).toRat (c1Z (bar X L) t ℓ M) := rfl

example (n : ℕ) :
    t (normalizedRoot t (ℓ.val ^ n)).ζ =
      Complex.exp (2 * Real.pi * Complex.I / (ℓ.val ^ n : ℕ)) :=
  normalizedRoot_apply t _

example (τ : Gal(L/k)) :
    cyclo k L ℓ τ = cyclotomicCharacter L ℓ τ.toRingEquiv := rfl

variable [Smooth X.π]

section Projective

variable [IsProjective X.π]

example (v : Et.cohomQ (bar X L).X ℓ 2) :
    (Set.range fun τ : Gal(L/k) =>
      ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 (act X L τ) v).Finite ↔
    v ∈ Submodule.span ℚ_[ℓ] (Set.range (c1Q (bar X L) t ℓ)) := by
  change v ∈ potential X L ℓ ↔ v ∈ divisorSpan X L t ℓ
  rw [geometric X L t ℓ]

example (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ Submodule.span ℚ_[ℓ] (Set.range fun M : X.X.Line =>
      c1Q (bar X L) t ℓ ((cart X L).hom.lineMap M)) ↔
    ∀ τ : Gal(L/k), ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 (act X L τ) v = v :=
  arithmetic X L t ℓ v

example (v : Et.cohomZ (bar X L).X ℓ 2) :
    (Set.range fun τ : Gal(L/k) =>
      (cyclo k L ℓ τ).val • Et.pullZ ℓ 2 (act X L τ) v).Finite ↔
    v ∈ Submodule.span ℤ_[ℓ] (Set.range (c1Z (bar X L) t ℓ)) := by
  change v ∈ potentialZ X L ℓ ↔ v ∈ divisorSpanZ X L t ℓ
  rw [geometric_integral X L t ℓ]

open PeriodRelations.Picard
open scoped TensorProduct

example (σ : Gal(L/k)) (x : ℤ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    cycleZ X L t ℓ (galoisNSBase X L ℤ_[ℓ] σ x) =
      (cyclo k L ℓ σ).val • Et.pullZ ℓ 2 (act X L σ) (cycleZ X L t ℓ x) :=
  cycleZ_equivariant X L t ℓ σ x

example (σ : Gal(L/k)) (M : (bar X L).X.Line) :
    galoisNS X L σ (clNS (bar X L) M) = clNS (bar X L) ((act X L σ).lineMap M) :=
  galoisNS_clNS X L σ M

example :
    Representation.invariants (galoisNSBase X L ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]]
      Representation.invariants (rhoTwZ X L ℓ) :=
  fixedZ X L t ℓ

example :
    Representation.invariants (galoisNSBase X L ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]]
      Representation.invariants (rhoTw X L ℓ) :=
  fixedQ X L t ℓ

end Projective

section QuasiProjective

variable [IsQuasiProjective X.π]

example (v : Et.cohomQ (bar X L).X ℓ 2) :
    (Set.range fun τ : Gal(L/k) =>
      ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 (act X L τ) v).Finite ↔
    v ∈ Submodule.span ℚ_[ℓ] (Set.range (c1Q (bar X L) t ℓ)) := by
  change v ∈ potential X L ℓ ↔ v ∈ divisorSpan X L t ℓ
  rw [geometric_open X L t ℓ]

example (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ Submodule.span ℚ_[ℓ] (Set.range fun M : X.X.Line =>
      c1Q (bar X L) t ℓ ((cart X L).hom.lineMap M)) ↔
    ∀ τ : Gal(L/k), ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 (act X L τ) v = v :=
  arithmetic_open X L t ℓ v

example (v : Et.cohomZ (bar X L).X ℓ 2) :
    (Set.range fun τ : Gal(L/k) =>
      (cyclo k L ℓ τ).val • Et.pullZ ℓ 2 (act X L τ) v).Finite ↔
    v ∈ Submodule.span ℤ_[ℓ] (Set.range (c1Z (bar X L) t ℓ)) := by
  change v ∈ potentialZ X L ℓ ↔ v ∈ divisorSpanZ X L t ℓ
  rw [geometric_integral_open X L t ℓ]

example (v : Et.cohomQ (bar X L).X ℓ 2) :
    (∃ E : IntermediateField k L, FiniteDimensional k E ∧
      ∀ σ ∈ E.fixingSubgroup,
        ((cyclo k L ℓ σ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 (act X L σ) v = v) ↔
      v ∈ Submodule.span ℚ_[ℓ] (Set.range (c1Q (bar X L) t ℓ)) := by
  have h := finite_orbit_iff_finite_fix X L ℓ v
  rw [geometric_open X L t ℓ] at h
  exact h.symm

example (v : Et.cohomZ (bar X L).X ℓ 2) :
    (∃ E : IntermediateField k L, FiniteDimensional k E ∧
      ∀ σ ∈ E.fixingSubgroup,
        (cyclo k L ℓ σ).val • Et.pullZ ℓ 2 (act X L σ) v = v) ↔
      v ∈ Submodule.span ℤ_[ℓ] (Set.range (c1Z (bar X L) t ℓ)) := by
  have h := finite_orbit_iff_finite_fix_integral X L ℓ v
  rw [geometric_integral_open X L t ℓ] at h
  exact h.symm

end QuasiProjective
end CheckDivisors

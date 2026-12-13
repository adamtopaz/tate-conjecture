module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Detecting a saturated subgroup after extension of coefficients

A saturated subgroup P of B has flat quotient over ℤ. This detects the
base change of P along an injective coefficient map even if B has torsion.
-/

public section

namespace Tate

open scoped TensorProduct

variable {B : Type*} [AddCommGroup B] (P : Submodule ℤ B)

/-- The subgroup contains every division of each of its elements. -/
@[expose] def Saturated : Prop := ∀ n : ℕ, n ≠ 0 → ∀ b : B, n • b ∈ P → b ∈ P

theorem Saturated.torsionFree (h : Saturated P) :
    Module.IsTorsionFree ℤ (B ⧸ P) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro z y hy
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  obtain ⟨b, rfl⟩ := P.mkQ_surjective y
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply h z.natAbs (Int.natAbs_ne_zero.mpr hz)
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases le_total 0 z with hpos | hneg
  · rwa [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg, neg_smul]
    exact P.neg_mem hy

private theorem mem_baseChange_iff_quotient {A : Type*} [CommRing A] (x : A ⊗[ℤ] B) :
    x ∈ P.baseChange A ↔ P.mkQ.lTensor A x = 0 := by
  rw [← LinearMap.mem_ker, lTensor_mkQ]
  rfl

/-- A coefficient injection reflects membership in the span after base change. -/
theorem Saturated.mem_baseChange_iff {S K : Type*} [CommRing S] [CommRing K]
    (h : Saturated P) (i : S →ₗ[ℤ] K) (hi : Function.Injective i) (x : S ⊗[ℤ] B) :
    i.rTensor B x ∈ P.baseChange K ↔ x ∈ P.baseChange S := by
  let := h.torsionFree P
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := B ⧸ P) i hi
  have comm : P.mkQ.lTensor K (i.rTensor B x) =
      i.rTensor (B ⧸ P) (P.mkQ.lTensor S x) := by
    induction x using TensorProduct.inductionOn with
    | tmul => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
  rw [mem_baseChange_iff_quotient, mem_baseChange_iff_quotient, comm,
    map_eq_zero_iff _ hinj]

end Tate

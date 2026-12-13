module

public import Tate.Fiber
public import Tate.Lefschetz
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed

/-! # Transport of the Hodge filtration to the geometric fiber -/

public section
noncomputable section

namespace Tate

open OAI.NumberTheory.Transcendence AlgebraicGeometry
open Arith.Local MumfordTate MumfordTate.H MumfordTate.H.CI Cell Deep

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K)

/-- Complexification commutes with passage to the geometric fiber. -/
theorem castB_bettiBase (i : ℤ) (x) :
    (single (Fiber.bar X)).castB (Sp.pt (algebraMap qbar ℂ)) i ℚ ℂ (bettiBase X ℚ i x) =
      bettiBase X ℂ i ((single X).castB (Sp.pt (algebraMap K ℂ)) i ℚ ℂ x) := by
  erw [bettiBase_apply, bettiBase_apply, ← coeffB_algebraMap, Along.coeffB_pullB,
    coeffB_algebraMap]
  rfl

/-- Strictness on mixed Hodge structures and the Betti base-change isomorphism
identify the two filtrations, with no projectivity hypothesis. -/
theorem bettiBase_mem_F [Geo.Mixed] (i a : ℤ) (x) :
    bettiBase X ℂ i x ∈ (single (Fiber.bar X)).F (algebraMap qbar ℂ) i a ↔
      x ∈ (single X).F (algebraMap K ℂ) i a := by
  have h := Along.mapsHodge_pullB i
    (show (algebraMap qbar ℂ).comp (inclQbar K).toRingHom = algebraMap K ℂ from rfl)
    (Along.singleCart (Fiber.cart X))
  have hf : ((single X).F (algebraMap K ℂ) i a).map (bettiBase X ℂ i).toLinearMap =
      LinearMap.range (bettiBase X ℂ i).toLinearMap ⊓
        (single (Fiber.bar X)).F (algebraMap qbar ℂ) i a := h.map_F a
  constructor
  · intro hx
    have hx' : bettiBase X ℂ i x ∈
        ((single X).F (algebraMap K ℂ) i a).map (bettiBase X ℂ i).toLinearMap := by
      rw [hf]
      exact ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨y, hy, he⟩ := hx'
    exact (bettiBase X ℂ i).injective he ▸ hy
  · intro hx
    have hx' : bettiBase X ℂ i x ∈
        ((single X).F (algebraMap K ℂ) i a).map (bettiBase X ℂ i).toLinearMap :=
      ⟨x, hx, rfl⟩
    rw [hf] at hx'
    exact hx'.2

/-- Passing to the geometric fiber carries the entire rational filtration step
onto the corresponding rational filtration step. -/
theorem bettiBase_rationalF1 [Geo.Mixed] :
    bettiBase X ℚ 2 '' (rationalF1 X (algebraMap K ℂ) : Set _) =
      (rationalF1 (Fiber.bar X) (algebraMap qbar ℂ) : Set _) := by
  ext y
  obtain ⟨x, rfl⟩ := (bettiBase X ℚ 2).surjective y
  rw [SetLike.mem_coe, mem_rationalF1_iff, castB_bettiBase, bettiBase_mem_F,
    ← mem_rationalF1_iff]
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact (bettiBase X ℚ 2).injective hzx ▸ hz
  · exact fun hx => ⟨x, hx, rfl⟩

end Tate

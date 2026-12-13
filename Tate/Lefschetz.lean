module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kernel
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Rational Lefschetz (1,1)

For a smooth projective variety over an algebraically closed field embedded in ℂ,
the rational classes in the first Hodge filtration step on degree two Betti cohomology
are spanned by first Chern classes of algebraic line bundles.

We use the single cell of the variety for compatibility with the comparison theorem.
`rational_lefschetz_betti` gives the same statement on ordinary singular cohomology.
The passage from integral to rational classes uses localization, which allows torsion
in integral cohomology.
-/

@[expose] public section
noncomputable section

namespace Tate

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors

variable {k : Type} [Field k] (X : SchFT k) (s : k →+* ℂ)

/-- Rational classes whose complexifications belong to the first Hodge filtration step. -/
def rationalF1 : Submodule ℚ ((Cell.single X).HB (Sp.pt s) ℚ 2) :=
  (((Cell.single X).F s 2 1).restrictScalars ℚ).comap
    ((Cell.single X).castB (Sp.pt s) 2 ℚ ℂ)

theorem mem_rationalF1_iff (x : (Cell.single X).HB (Sp.pt s) ℚ 2) :
    x ∈ rationalF1 X s ↔
      (Cell.single X).castB (Sp.pt s) 2 ℚ ℂ x ∈ (Cell.single X).F s 2 1 :=
  Iff.rfl

/-- Conjugation fixes rational classes, so the conjugate filtration adds no condition. -/
theorem mem_rationalF1_iff_type11 (x : (Cell.single X).HB (Sp.pt s) ℚ 2) :
    x ∈ rationalF1 X s ↔
      (Cell.single X).castB (Sp.pt s) 2 ℚ ℂ x ∈
        (Cell.single X).F s 2 1 ⊓ (Cell.single X).barF s 2 1 := by
  rw [mem_rationalF1_iff, Submodule.mem_inf, Cell.mem_barF, Cell.barB_castB, and_self]

/-- Purity makes the weight condition on degree two automatic. -/
theorem weight_two_eq_top [Geo.Mixed] [Smooth X.π] [IsProjective X.π] :
    (Cell.single X).W s ℚ 2 2 = ⊤ :=
  Cell.projective_W_top s ℚ X le_rfl

/-- The two filtration tests for a rational Hodge vector after a single Tate twist. -/
theorem mem_rationalF1_iff_weight_hodge [Geo.Mixed] [Smooth X.π] [IsProjective X.π]
    (x : (Cell.single X).HB (Sp.pt s) ℚ 2) :
    x ∈ rationalF1 X s ↔
      x ∈ (Cell.single X).W s ℚ 2 2 ∧
      (Cell.single X).castB (Sp.pt s) 2 ℚ ℂ x ∈ (Cell.single X).F s 2 1 := by
  simp only [mem_rationalF1_iff, weight_two_eq_top, Submodule.mem_top, true_and]

/-- The rational Betti first Chern class in single-cell coordinates. -/
def bettiC1 (L : X.X.Line) : (Cell.single X).HB (Sp.pt s) ℚ 2 :=
  (Cell.singleB (Sp.pt s) ℚ 2 X).symm (Betti.extendH ℤ ℚ _ 2 (X.c1 (Sp.pt s) L))

theorem singleB_bettiC1 (L : X.X.Line) :
    Cell.singleB (Sp.pt s) ℚ 2 X (bettiC1 X s L) =
      Betti.extendH ℤ ℚ _ 2 (X.c1 (Sp.pt s) L) :=
  (Cell.singleB (Sp.pt s) ℚ 2 X).apply_symm_apply _

theorem bettiC1_eq_castB (L : X.X.Line) :
    bettiC1 X s L = (Cell.single X).castB (Sp.pt s) 2 ℤ ℚ
      ((Cell.singleB (Sp.pt s) ℤ 2 X).symm (X.c1 (Sp.pt s) L)) := by
  apply (Cell.singleB (Sp.pt s) ℚ 2 X).injective
  rw [singleB_bettiC1, Cell.singleB_castB, LinearEquiv.apply_symm_apply]

/-- The rational filtration test on an integral class is the input to integral Lefschetz. -/
theorem castB_mem_rationalF1_iff (z : (Cell.single X).HB (Sp.pt s) ℤ 2) :
    (Cell.single X).castB (Sp.pt s) 2 ℤ ℚ z ∈ rationalF1 X s ↔
      PeriodRelations.Picard.InF1 X s (Cell.singleB (Sp.pt s) ℤ 2 X z) := by
  rw [mem_rationalF1_iff, Cell.castB_castB, PeriodRelations.Picard.InF1,
    ← Cell.singleB_castB, LinearEquiv.symm_apply_apply]

/-- A nonzero integral multiple of each rational Betti class lifts to integral cohomology. -/
theorem exists_integral_multiple [Cell.HBFinite] (x : (Cell.single X).HB (Sp.pt s) ℚ 2) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : (Cell.single X).HB (Sp.pt s) ℤ 2,
      d • x = (Cell.single X).castB (Sp.pt s) 2 ℤ ℚ z := by
  let f := (Cell.single X).castB (Sp.pt s) 2 ℤ ℚ
  have : IsLocalizedModule ℤ⁰ f := (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ f).mpr
    ((Cell.single X).isBaseChange_castB (Sp.pt s) 2 ℤ ℚ)
  obtain ⟨⟨z, d⟩, h⟩ := IsLocalizedModule.surj ℤ⁰ f x
  exact ⟨d, nonZeroDivisors.ne_zero d.property, z, h⟩

variable [IsAlgClosed k] [Smooth X.π] [IsProjective X.π]
  [Betti.AnRegular] [PeriodRelations.Picard.ChernLaws] [Analytic.Connectivity]
  [PeriodRelations.Picard.Algebraization] [Geo.HodgeComparison]

theorem bettiC1_mem_rationalF1 (L : X.X.Line) : bettiC1 X s L ∈ rationalF1 X s := by
  rw [bettiC1_eq_castB, castB_mem_rationalF1_iff, LinearEquiv.apply_symm_apply,
    PeriodRelations.Picard.lefschetz]
  exact ⟨L, rfl⟩

/-- A rational Hodge class in degree two is a single Chern class up to a denominator. -/
theorem exists_zsmul_eq_bettiC1 (x : (Cell.single X).HB (Sp.pt s) ℚ 2)
    (hx : x ∈ rationalF1 X s) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ L : X.X.Line, d • x = bettiC1 X s L := by
  obtain ⟨d, hd, z, hz⟩ := exists_integral_multiple X s x
  have h : (Cell.single X).castB (Sp.pt s) 2 ℤ ℚ z ∈ rationalF1 X s := by
    rw [← hz]
    exact zsmul_mem hx d
  rw [castB_mem_rationalF1_iff, PeriodRelations.Picard.lefschetz] at h
  obtain ⟨L, hL⟩ := h
  refine ⟨d, hd, L, ?_⟩
  rw [hz, bettiC1_eq_castB, hL, LinearEquiv.symm_apply_apply]

/-- Rational Lefschetz (1,1) on the single cell of a smooth projective variety. -/
theorem rational_lefschetz :
    rationalF1 X s = Submodule.span ℚ (Set.range (bettiC1 X s)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨d, hd, L, hL⟩ := exists_zsmul_eq_bettiC1 X s x hx
    apply (Submodule.smul_mem_iff _ (Int.cast_ne_zero.mpr hd : (d : ℚ) ≠ 0)).mp
    rw [Int.cast_smul_eq_zsmul, hL]
    exact Submodule.subset_span (Set.mem_range_self L)
  · apply Submodule.span_le.mpr
    rintro _ ⟨L, rfl⟩
    exact bettiC1_mem_rationalF1 X s L

/-- The same characterization in ordinary singular cohomology. -/
theorem rational_lefschetz_betti (x : Betti.cohom ℚ (X.pt (Sp.pt s)) 2) :
    (Cell.singleB (Sp.pt s) ℂ 2 X).symm (Betti.extendH ℚ ℂ _ 2 x) ∈
      (Cell.single X).F s 2 1 ↔
    x ∈ Submodule.span ℚ
      (Set.range fun L : X.X.Line => Betti.extendH ℤ ℚ _ 2 (X.c1 (Sp.pt s) L)) := by
  have hc : (fun L : X.X.Line => Betti.extendH ℤ ℚ _ 2 (X.c1 (Sp.pt s) L)) =
      (Cell.singleB (Sp.pt s) ℚ 2 X).toLinearMap ∘ bettiC1 X s :=
    funext fun L => (singleB_bettiC1 X s L).symm
  rw [hc, Set.range_comp, ← Submodule.map_span, ← rational_lefschetz,
    Submodule.mem_map_equiv, mem_rationalF1_iff]
  obtain ⟨y, rfl⟩ := (Cell.singleB (Sp.pt s) ℚ 2 X).surjective x
  rw [← Cell.singleB_castB, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Tate

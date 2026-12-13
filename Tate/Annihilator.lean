module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.PD.SupportGauge
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Transcendence.Geo.PD.An
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.SupportInf

/-!
# Detecting the image of restriction by Poincaré duality

For a smooth open U in a smooth proper X with boundary D, test a class on U
against compactly supported cohomology. It comes from X if and only if
the resulting functional vanishes on the kernel of Hᵏ(X,D) → Hᵏ(X).
Indeed, an annihilating functional factors through this map, and the
functional on Hᵏ(X) comes from a class on X by absolute duality.

The untwisted pairing scales by the d-th power of the cohomological
character. Complementary twists therefore make the pairing invariant.
-/

public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open Analytic Betti Cell

private theorem mem_range_pullH_iff {R : Type} [Field R] [Poincare]
    {D X U : Type} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace U]
    [Plots X] [Plots U] {b : C(D, X)} {j : C(U, X)} {d : ℕ}
    (p : CompactPair b j d) (dx : PureDim X d) (hj : ∀ x, HolIsoAt j x)
    (fx : MVFinite X) (fd : MVFinite D)
    {i n : ℤ} (h : i + n = 2 * d) (x : cohom R U i) :
    x ∈ LinearMap.range (pullH R j i) ↔
      ∀ y, πH R b n y = 0 → dualPair b j d h x y = 0 := by
  have := p.compact
  constructor
  · rintro ⟨z, rfl⟩ y hy
    rw [p.dualPair_pullH dx hj, hy, map_zero, map_zero]
  · intro hv
    have hf : dualPair b j d h x ∈ LinearMap.range (πH R b n).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact hv
    obtain ⟨f, hf⟩ := hf
    obtain ⟨z, hz⟩ := (isInverse_compact R p.regular dx fx h).bijective_left.surjective f
    refine ⟨z, (p.isInverse R fx fd h).bijective_left.injective ?_⟩
    ext y
    rw [p.dualPair_pullH dx hj]
    exact (DFunLike.congr_fun hz (πH R b n y)).trans (DFunLike.congr_fun hf y)

variable {k : Type} [Field k] {D X U : SchFT k} {b : D ⟶ X} {j : U ⟶ X}
  {d : ℕ} {i n : ℤ}

/-- The union of the boundary divisors is the complementary closed
subscheme used in the relative cohomology of the compactification. -/
theorem pdPair_snc (B : SNC k) (dx : ∀ z, B.bar.π.rdim z = d) :
    SFT.PDPair (B.bar.closedImm (iInf B.D)) B.j d := by
  refine ⟨⟨inferInstance, inferInstance, ?_⟩, inferInstance, inferInstance, fun z =>
    (B.j.rdim_π z).trans (dx _)⟩
  rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι]
  ext x
  rw [Set.mem_compl_iff, B.range]
  exact not_exists.symm.trans
    (not_congr (Scheme.IdealSheafData.mem_support_iInf B.D x).symm)

/-- A Betti class comes from the compactification exactly when it annihilates
the kernel of the map from compactly supported to absolute cohomology of X. -/
theorem mem_range_pullB_iff_dualPairB [AnRegular] [Poincare] [Smooth X.π]
    (s : k →+* ℂ) (p : SFT.PDPair b j d) (dx : ∀ z, X.π.rdim z = d)
    (h : i + n = 2 * d) (x : (single U).HB (Sp.pt s) ℂ i) :
    x ∈ LinearMap.range (pullB (Sp.pt s) ℂ i (singleMap j)) ↔
      ∀ y, pullB (Sp.pt s) ℂ n (inCone (singleMap b)) y = 0 →
        dualPairB (Sp.pt s) ℂ b j d h x y = 0 := by
  have := p.openImm
  let t := Sp.pt s
  have e := mem_range_pullH_iff (p.compactPair t)
    (fun z => dx _ ▸ X.π.hasDim_an z) (j.hom.holIsoAt_an j.over)
    (X.mvFinite t) (D.mvFinite t) h (singleB t ℂ i U x)
  constructor
  · intro hx y hy
    rw [dualPairB_apply]
    refine e.mp ?_ _ ?_
    · obtain ⟨z, hz⟩ := hx
      exact ⟨_, (singleB_pullB ..).symm.trans (congrArg (singleB t ℂ i U) hz)⟩
    · rw [πH_pairB, hy, map_zero]
  · intro hx
    have hv : singleB t ℂ i U x ∈ LinearMap.range (pullH ℂ (j.an t) i) := by
      refine e.mpr ?_
      intro y hy
      obtain ⟨z, rfl⟩ := (pairB t ℂ n b).surjective y
      rw [πH_pairB, map_eq_zero_iff _ (singleB t ℂ n X).injective] at hy
      exact hx z hy
    obtain ⟨z, hz⟩ := hv
    refine ⟨(singleB t ℂ i X).symm z, (singleB t ℂ i U).injective ?_⟩
    rw [singleB_pullB, LinearEquiv.apply_symm_apply, hz]

private theorem pairing_twist {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : M →ₗ[ℂ] N →ₗ[ℂ] ℂ)
    (A : Module.End ℂ M) (B : Module.End ℂ N) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x y, P (A x) (B y) = c ^ d * P x y)
    {a t : ℤ} (e : a + t = d) (x y) :
    P ((c⁻¹ ^ a • A) x) ((c⁻¹ ^ t • B) y) = P x y := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul P, LinearMap.smul_apply,
    map_smul, smul_smul, ← zpow_add₀ (inv_ne_zero hc), e, zpow_natCast, inv_pow,
    smul_eq_mul, h, inv_mul_cancel_left₀ (pow_ne_zero _ hc)]

variable [AnRegular] [Poincare] [KunB] [HBFinite] {s : k →+* ℂ}

/-- Complementary Tate twists make the pairing invariant under every gauge. -/
theorem dualPairB_twist (g : Gauge s) (p : SFT.PDPair b j d)
    (h : i + n = 2 * d) {a t : ℤ} (e : a + t = d)
    (x : (single U).HB (Sp.pt s) ℂ i) (y : (pair b).HB (Sp.pt s) ℂ n) :
    dualPairB (Sp.pt s) ℂ b j d h
        ((g.chi⁻¹ ^ a • g.actB (single U) i) x)
        ((g.chi⁻¹ ^ t • g.actB (pair b) n) y) =
      dualPairB (Sp.pt s) ℂ b j d h x y :=
  pairing_twist _ _ _ g.chi_ne_zero (BaseGauge.dualPairB_actB g.chi_ne_zero p h) e x y

/-- A fixed H²(1) vector induces an invariant functional in complementary
degree with twist d − 1. The integer twist also covers dimension zero. -/
theorem dualPairB_twist_fixed (g : Gauge s) (p : SFT.PDPair b j d)
    (h : 2 + n = 2 * d) {x : (single U).HB (Sp.pt s) ℂ 2}
    (hx : (g.chi⁻¹ • g.actB (single U) 2) x = x) (y : (pair b).HB (Sp.pt s) ℂ n) :
    dualPairB (Sp.pt s) ℂ b j d h x
        ((g.chi⁻¹ ^ ((d : ℤ) - 1) • g.actB (pair b) n) y) =
      dualPairB (Sp.pt s) ℂ b j d h x y := by
  simpa only [zpow_one, hx] using
    dualPairB_twist g p h (show (1 : ℤ) + ((d : ℤ) - 1) = d by omega) x y

end Tate.FieldBase

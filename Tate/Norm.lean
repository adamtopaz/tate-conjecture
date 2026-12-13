module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber
public import OAI.NumberTheory.Transcendence.Geo.Proj.General
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Galois

/-!
# Descent of a product of geometric line bundles

Given a finite family of projective maps permuted by Galois, evaluate
the same ground-field linear form on every map and multiply the
resulting sections. At each point a general linear form works for all
the maps at once. These invariant sections therefore generate the
product line bundle, so its classifying map descends.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.CI

namespace Tate

section Sections

variable {k : Type} [Field k] {Y : Scheme.{0}} {ι : Type} [Fintype ι]
    {P : Type*} [Fintype P] (d : Y ⟶ Sp k) (fam : P → (Y ⟶ PSpace ι))

private def normSections (c : ι → k) : Y.Raw :=
  ∏ t, ∑ i, d.spCoord (c i) * (fam t).rawMap (PSpace.X i)

private theorem normSections_generate [Infinite k] :
    (∏ t, (fam t).lineMap (PSpace.O1 ι)).Generates (normSections d fam) := by
  constructor
  · intro c
    unfold normSections
    refine LineBundle.reg_prod fun t _ => LineBundle.reg_sum fun i _ => ?_
    exact ((PSpace.generates_pull_X (fam t)).reg i).left_mul
      (fun x => (d.regAt_spCoord (c i) x).to𝒪)
  · intro y
    have h : ∀ᶠ c in generalCoefficients ι k, ∀ t,
        IsUnit ((∑ i, d.spCoord (c i) * (fam t).rawMap (PSpace.X i)) y) := by
      refine eventually_all.mpr fun t => ?_
      simpa only [zero_add] using
        d.eventually_isUnit_sum 0 ((PSpace.generates_pull_X (fam t)).exists_isUnit y)
    obtain ⟨c,hc⟩ := h.exists
    refine ⟨c, ?_⟩
    rw [normSections, Finset.prod_apply]
    exact IsUnit.prod_univ_iff.mpr hc

private theorem normSections_invariant (g : Y ⟶ Y) (e : P ≃ P)
    (hd : g ≫ d = d) (hf : ∀ t, g ≫ fam t = fam (e t)) (c : ι → k) :
    g.rawMap (normSections d fam c) = normSections d fam c := by
  unfold normSections
  rw [map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp e
    (fun t => ∑ i, d.spCoord (c i) * (fam t).rawMap (PSpace.X i)))
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← Scheme.Hom.comp_spCoord, hd, ← RingHom.comp_apply,
    ← Scheme.Hom.comp_rawMap, hf]

end Sections

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- A product of pullbacks of O(1) along a Galois-permuted family is the
pullback of an actual line bundle on the ground scheme, up to isomorphism.
The family may contain repetitions. -/
theorem exists_norm_line (X : SchFT K) {ι : Type} [Fintype ι]
    {P : Type*} [Group P] [Fintype P] (q : GK K →* P)
    (fam : P → ((Fiber.bar X).X ⟶ PSpace ι))
    (hf : ∀ g t, Fiber.act X g ≫ fam t = fam (q g * t)) :
    ∃ L : X.X.Line, ((Fiber.cart X).hom.lineMap L).Isomorphic
      (∏ t, (fam t).lineMap (PSpace.O1 ι)) := by
  let d := (Fiber.cart X).hom ≫ X.π
  have h := normSections_generate d fam
  have inv (g : GK K) : Fiber.act X g ≫ h.hom = h.hom := by
    have hc := h.hasCoords.comp (Fiber.act X g)
    have e : (fun c => (Fiber.act X g).rawMap (normSections d fam c)) =
        normSections d fam :=
      funext (normSections_invariant d fam _ (Equiv.mulLeft (q g))
        (Fiber.act_cart_assoc X g X.π) (hf g))
    rw [e] at hc
    exact hc.unique h.hasCoords
  let : Algebra K qbar := (inclQbar K).toRingHom.toAlgebra
  have : Scheme.IsSeparated (PSpace (ι → K)) := by rw [PSpace.eq_proj]; infer_instance
  obtain ⟨F,hF⟩ := exists_desc_galois (k := K) (K := qbar) (Fiber.cart X).pb h.hom (by
    intro σ
    let g : GK K := ⟨σ.restrictScalars ℚ, (mem_GK K).mpr fun x hx =>
      σ.commutes (⟨(x : ℂ),hx⟩ : K)⟩
    exact ⟨Fiber.act X g, Fiber.act_cart X g, Fiber.act_π X g, inv g⟩)
  refine ⟨F.lineMap (PSpace.O1 _), ?_⟩
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hF]
  exact h.hom_lineMap

end Tate

module

public import Tate.FieldAction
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

namespace Tate.FieldBase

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

variable {k : Type} [Field k] [CharZero k] (X : SchFT k) (L : Type)
    [Field L] [Algebra k L] [IsAlgClosed L]

/-- A product of pullbacks of O(1) along a Galois-permuted family is the
pullback of an actual line bundle on the ground scheme, up to isomorphism.
The family may contain repetitions. -/
theorem exists_norm_line {ι : Type} [Fintype ι]
    {P : Type*} [Group P] [Fintype P] (q : Gal(L/k) →* P)
    (fam : P → ((bar X L).X ⟶ PSpace ι))
    (hf : ∀ g t, act X L g ≫ fam t = fam (q g * t)) :
    ∃ M : X.X.Line, ((cart X L).hom.lineMap M).Isomorphic
      (∏ t, (fam t).lineMap (PSpace.O1 ι)) := by
  let d := (cart X L).hom ≫ X.π
  have h := normSections_generate d fam
  have inv (g : Gal(L/k)) : act X L g ≫ h.hom = h.hom := by
    have hc := h.hasCoords.comp (act X L g)
    have e : (fun c => (act X L g).rawMap (normSections d fam c)) =
        normSections d fam :=
      funext (normSections_invariant d fam _ (Equiv.mulLeft (q g))
        (act_cart_assoc X L g X.π) (hf g))
    rw [e] at hc
    exact hc.unique h.hasCoords
  have : Scheme.IsSeparated (PSpace (ι → k)) := by rw [PSpace.eq_proj]; infer_instance
  obtain ⟨F,hF⟩ := exists_desc_galois (k := k) (K := L) (cart X L).pb h.hom
    (fun g => ⟨act X L g, act_cart X L g, act_π X L g, inv g⟩)
  refine ⟨F.lineMap (PSpace.O1 _), ?_⟩
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hF]
  exact h.hom_lineMap

end Tate.FieldBase

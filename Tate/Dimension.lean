module

public import Tate.Peel
public import OAI.NumberTheory.Transcendence.Geo.Deligne.OpenImage
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod
import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# From pure compactifications to arbitrary open immersions

Resolve the complement and use invariance of the image under proper
modifications. Clopen pieces then remove the equidimensionality restriction.
Adapted from the argument of OpenAI's `Geo.Deligne.LowestProof` (Apache 2.0),
with invariance under a normalized gauge action in place of the weight bound.
-/

public section
noncomputable section

namespace Tate.FieldBase

open OAI.NumberTheory.Transcendence CategoryTheory Function AlgebraicGeometry
open Cell Betti Geo

attribute [local implicit_reducible] CategoryStruct.comp

variable {k : Type} [Field k] (s : k →+* ℂ) (i : ℤ)

private lemma dimension_pieces (X : SchFT k) (g : X.X → ℕ) (V : ℕ → X.X.Opens)
    (hv : ∀ d x, x ∈ V d ↔ g x = d) :
    Bijective (fun x d => pullB (Sp.pt s) ℂ i (singleMap (X.openImm (V d))) x) := by
  let f (d) := X.openImm (V d)
  have e (d) (x : X.pt (Sp.pt s)) :
      x ∈ Set.range ((f d).an (Sp.pt s)) ↔ g x.val.support = d := by
    rw [(f d).range_an, show (f d).hom = (V d).ι from rfl, Scheme.Opens.range_ι, SFT.mem_anSet]
    exact hv ..
  refine bijective_pullS_single_of_sigma ℂ (SFT.anFunctor (Sp.pt s)) f ?_ i
  change IsHomeomorph (fun z : (Σ d, (X.openSub (V d)).pt (Sp.pt s)) => (f z.1).an (Sp.pt s) z.2)
  refine ⟨continuous_sigma_iff.mpr fun d => ((f d).an _).continuous,
    isOpenMap_sigma.mpr fun d => ((f d).isOpenEmbedding_an _).isOpenMap, ?_, ?_⟩
  · rintro ⟨d,a⟩ ⟨d',b⟩ h
    obtain rfl : d = d' := ((e d _).mp ⟨a,h⟩).symm.trans ((e d' _).mp ⟨b,rfl⟩)
    exact congrArg _ (((f d).isOpenEmbedding_an _).injective h)
  · intro x
    obtain ⟨a,ha⟩ := (e _ x).mpr rfl
    exact ⟨⟨_,a⟩,ha⟩


variable [HBFinite] [Poincare] [AnRegular] [Resolution]
    {ι : Type*} (g : ι → Gauge s) (w : ι → ℂ)

/-- All classes fixed by the normalized operators lift through the given map. -/
@[expose] def LiftsFixed {U X : SchFT k} (j : U ⟶ X) : Prop :=
  ∀ x : (single U).HB (Sp.pt s) ℂ i,
    (∀ σ, (w σ • (g σ).actB (single U) i) x = x) →
    x ∈ LinearMap.range (pullB (Sp.pt s) ℂ i (singleMap j))

variable (h : ∀ (B : SNC k) (d : ℕ), (∀ x, B.bar.π.rdim x = d) → LiftsFixed s i g w B.j)

include h

private theorem lifts_projective_pure {d : ℕ} {X U : SchFT k}
    [Smooth X.π] [IsProjective X.π] (dx : ∀ x, X.π.rdim x = d)
    (j : U ⟶ X) [IsOpenImmersion j.hom] : LiftsFixed s i g w j := by
  have : CharZero k := s.charZero
  have := IsProjective.isQuasiProjective X.π
  have := IsProjective.isProper X.π
  obtain ⟨M, p, hp⟩ := Resolution.resolve j.hom X.π inferInstance
  have := hp.projective_comp inferInstance
  let B := M.snPair (U := U) j.over
  have := IsProjective.isProper B.bar.π
  let f : B.bar ⟶ X := ⟨p, hp.over⟩
  have db (x) : B.bar.π.rdim x = d := M.rdim_eq (fun u => by
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add, dx]) x
  intro x hx
  obtain ⟨y, rfl⟩ := h B d db x hx
  obtain ⟨z, hz⟩ := range_pullH_an_le_of_modification (R := ℂ)
    (Sp.pt s) B.j j db dx f (SFT.Hom.ext hp.comm) hp.preimage.le
    (LinearMap.mem_range_self _ (singleB _ ℂ i _ y))
  obtain ⟨z, rfl⟩ := (singleB _ ℂ i X).surjective z
  exact ⟨z, (singleB (Sp.pt s) ℂ i U).injective
    ((singleB_pullB ..).trans (hz.trans (singleB_pullB ..).symm))⟩

private theorem lifts_pure {d : ℕ} {X U : SchFT k} [Smooth X.π]
    [IsQuasiProjective X.π] (dx : ∀ x, X.π.rdim x = d)
    (j : U ⟶ X) [IsOpenImmersion j.hom] : LiftsFixed s i g w j := by
  have : CharZero k := s.charZero
  obtain ⟨M, _⟩ := Resolution.compactify X.π inferInstance
  let B := M.snPair (U := X) rfl
  let p : X ⟶ B.bar := B.j
  have : IsOpenImmersion p.hom := B.openImm
  have : IsOpenImmersion (j ≫ p).hom := by rw [SFT.comp_hom]; infer_instance
  intro x hx
  obtain ⟨y, rfl⟩ := lifts_projective_pure s i g w h (M.rdim_eq dx) (j ≫ p) x hx
  rw [singleMap_comp]
  exact ⟨_, (pullS_comp_apply _ _ _ _ _ y).symm⟩

/-- No purity or connectedness restriction on the ambient scheme. -/
theorem liftsFixed_open {X U : SchFT k} [Smooth X.π] [IsQuasiProjective X.π]
    (j : U ⟶ X) [IsOpenImmersion j.hom] : LiftsFixed s i g w j := by
  intro x hx
  let V (d : ℕ) : X.X.Opens := ⟨_, X.π.isLocallyConstant_rdim.isOpen_fiber d⟩
  let f d := X.openImm (V d)
  let u d := U.openImm (j.hom ⁻¹ᵁ V d)
  let r d := j.openSub _ (V d) le_rfl
  have lifts (d) :
      pullB (Sp.pt s) ℂ i (singleMap (u d)) x ∈
        LinearMap.range (pullB (Sp.pt s) ℂ i (singleMap (r d))) := by
    have : Smooth (X.openSub (V d)).π := by rw [← (f d).over]; infer_instance
    have : IsQuasiProjective (X.openSub (V d)).π := by
      rw [← (f d).over]
      exact IsQuasiProjective.comp_isImmersion ..
    have : IsOpenImmersion (r d).hom :=
      MorphismProperty.of_isPullback (j.isPullback_openSub (V d)).flip inferInstance
    refine lifts_pure s i g w h (d := d) ?_ (r d) _ ?_
    · intro y
      rw [← (f d).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
      exact y.property
    · intro σ
      rw [← pullB_smul_actB, hx]
  choose z hz using fun d => (LinearMap.mem_range).mp (lifts d)
  obtain ⟨y, rfl⟩ := (dimension_pieces s i X X.π.rdim V (fun _ _ => Iff.rfl)).surjective z
  refine ⟨y, (dimension_pieces s i U (X.π.rdim ∘ j.hom)
    (fun d => j.hom ⁻¹ᵁ V d) (fun _ _ => Iff.rfl)).injective (funext fun d => ?_)⟩
  refine Eq.trans ?_ (hz d)
  unfold pullB
  rw [← pullS_comp_apply, ← pullS_comp_apply, ← singleMap_comp, ← singleMap_comp,
    show r d ≫ f d = u d ≫ j from j.openSub_imm ..]

end Tate.FieldBase

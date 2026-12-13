module

public import Tate.FieldGauge
public import Tate.FieldPull
public import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Galois
import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB

/-!
# From geometric étale classes to Betti classes

We extend coefficients along the chosen embedding of ℚℓ into ℂ. The resulting
comparison on H² is natural in the scheme and reflects membership in pullback
images. For H²(1) it identifies the finite-orbit condition with the corresponding
condition on the étale gauges. These statements hold for arbitrary schemes
of finite type in the comparison framework.
-/

public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open Arith.Local Cell Groups MumfordTate MumfordTate.Spec

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes) {s : k →+* ℂ}
  (ht : t.comp (algebraMap k L) = s) [ArtinKit]

attribute [local implicit_reducible] SFT.forget

/-- The lift of rational Betti vectors exhibits ordinary geometric étale
cohomology as extension of scalars to ℚℓ. -/
theorem isBC_etLift :
    IsBC (algebraMap ℚ ℚ_[ℓ]) (etLift X L t ℓ ht) :=
  (IsBC.of_linearEquiv (singleETX (SFT.forget _) ℓ 2 (bar X L))).comp
    ((Along.isCart_singleCart (cart X L)).isBC_etLift ℓ 2 (Geo.hol_pt_comp ht))

/-- Scalar extension from ℓ-adic cohomology to complex Betti cohomology,
characterized by its value on the rational Betti classes. -/
def etToBetti : Et.cohomQ (bar X L).X ℓ 2 →ₛₗ[stdEmb ℓ] (single X).HB (Sp.pt s) ℂ 2 :=
  (isBC_etLift X L t ℓ ht).liftₛₗ (stdEmb ℓ)
    ((single X).coeffB (Sp.pt s) 2 ((stdEmb ℓ).comp (algebraMap ℚ ℚ_[ℓ])))

theorem etToBetti_etLift (x) :
    etToBetti X L t ℓ ht (etLift X L t ℓ ht x) = (single X).castB (Sp.pt s) 2 ℚ ℂ x := by
  rw [etToBetti, IsBC.liftₛₗ_apply,
    Subsingleton.elim ((stdEmb ℓ).comp (algebraMap ℚ ℚ_[ℓ])) (algebraMap ℚ ℂ),
    coeffB_algebraMap]

theorem isBC_etToBetti : IsBC (stdEmb ℓ) (etToBetti X L t ℓ ht) := by
  apply (isBC_etLift X L t ℓ ht).of_comp
  exact ((single X).isBaseChange_castB (Sp.pt s) 2 ℚ ℂ).isBC.congr
    (Subsingleton.elim ..) (fun x => (etToBetti_etLift X L t ℓ ht x).symm)

section Pullback

variable {X} {U : SchFT k}

theorem pullB_etToBetti (j : U ⟶ X) (v) :
    pullB (Sp.pt s) ℂ 2 (singleMap j) (etToBetti X L t ℓ ht v) =
      etToBetti U L t ℓ ht (pull j L ℓ v) := by
  induction v using (isBC_etLift X L t ℓ ht).induction with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x =>
    rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, pull_etLift,
      etToBetti_etLift, etToBetti_etLift]
    exact congrArg (_ • ·) (coeffB_pullB (Sp.pt s) 2 (singleMap j) (algebraMap ℚ ℂ) x).symm

/-- A vector comes from X precisely when its complex Betti realization does. -/
theorem etToBetti_mem_range_iff (j : U ⟶ X) (v) :
    etToBetti U L t ℓ ht v ∈ LinearMap.range (pullB (Sp.pt s) ℂ 2 (singleMap j)) ↔
      v ∈ LinearMap.range (pull j L ℓ) := by
  rw [← (isBC_etToBetti X L t ℓ ht).spanMap_range (pullB_etToBetti L t ℓ ht j),
    (isBC_etToBetti U L t ℓ ht).apply_mem_spanMap_iff]

end Pullback

omit [ArtinKit] in
private theorem equivFun_semilinear {K E : Type} [Field K] [Field E] {σ : K →+* E}
    {M : Type*} {N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {n : Type} [Fintype n] (b : Module.Basis n K M) (c : Module.Basis n E N)
    (f : M →ₛₗ[σ] N) (h : ∀ j, f (b j) = c j) (x) :
    c.equivFun (f x) = vecMap σ (b.equivFun x) := by
  apply c.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
  simp_rw [vecMap_apply, ← h, ← f.map_smulₛₗ]
  rw [← map_sum, b.sum_equivFun]

variable [Frames.Existence] [ArchTheory] [EtTate]

/-- The Tate-twisted action is the inverse-character twist of the gauge. -/
theorem etToBetti_rhoTw (σ : GalAt s) (τ : Gal(L/k)) (h : ∀ x, σ.val (t x) = t (τ x)) (v) :
    etToBetti X L t ℓ ht (rhoTw X L ℓ τ v) =
      ((etGaugeAt s ℓ σ).chi⁻¹ • (etGaugeAt s ℓ σ).actB (single X) 2)
        (etToBetti X L t ℓ ht v) := by
  let r := (single X).frames s 2
  obtain ⟨b, hb, hρ⟩ := exists_twisted_basis X L t ℓ ht r
  have hc (j) : etToBetti X L t ℓ ht (b j) = r.bcBasis j := by
    rw [hb, etToBetti_etLift, r.bcBasis_apply]
    rfl
  have e := equivFun_semilinear b r.bcBasis (etToBetti X L t ℓ ht) hc
  have w := etGaugeAt_twist ℓ σ r 1
  rw [twist_et, zpow_one, zpow_one, hρ σ τ h] at w
  apply r.bcBasis.equivFun.injective
  rw [e, ← LinearMap.toMatrix_mulVec_equivFun b b, vecMap_mulVec, w, ← e,
    LinearMap.toMatrix_mulVec_equivFun]

/-- Restriction from automorphisms of ℂ onto the absolute Galois group and
injectivity of scalar extension give the equivalence in both directions. -/
theorem etToBetti_finite_iff [Algebra.IsAlgebraic k L] (v) :
    (Set.range fun σ : GalAt s =>
      ((etGaugeAt s ℓ σ).chi⁻¹ • (etGaugeAt s ℓ σ).actB (single X) 2)
        (etToBetti X L t ℓ ht v)).Finite ↔ v ∈ potential X L ℓ := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  obtain ⟨res, hs, he⟩ := (restriction (s := s) (L := L)).2 t ht
  simp_rw [← etToBetti_rhoTw X L t ℓ ht _ _ (he _)]
  let f := fun τ => rhoTw X L ℓ τ v
  change (Set.range ((etToBetti X L t ℓ ht) ∘ (f ∘ res))).Finite ↔ (Set.range f).Finite
  rw [Set.range_comp, hs.range_comp, Set.finite_image_iff
    (isBC_etToBetti X L t ℓ ht).field_injective.injOn]

omit [ArtinKit] [Frames.Existence] [ArchTheory] [EtTate] in
private theorem exists_stabilizer {G V : Type*} [Group G] {K : Type} [Field K]
    [AddCommGroup V] [Module K V] (ρ : G →* Module.End K V)
    (v : V) (hv : (Set.range fun g => ρ g v).Finite) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ g : H, ρ g.val v = v := by
  let : MulAction G V :=
    { smul g x := ρ g x
      one_smul x := by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul g h x := by change ρ (g * h) x = ρ g (ρ h x); rw [map_mul]; rfl }
  refine ⟨MulAction.stabilizer G v, ⟨?_⟩, fun g => g.property⟩
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos hv).mpr (Set.range_nonempty _)).ne'

variable [Algebra.IsAlgebraic k L]

/-- A finite-index subgroup fixing the compared vector in the twisted action. -/
theorem etToBetti_fixed {v} (hv : v ∈ potential X L ℓ) :
    ∃ H : Subgroup (GalAt s), H.FiniteIndex ∧ ∀ σ : H,
      ((etGaugeAt s ℓ σ.val).chi⁻¹ • (etGaugeAt s ℓ σ.val).actB (single X) 2)
        (etToBetti X L t ℓ ht v) = etToBetti X L t ℓ ht v := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  obtain ⟨res, -, he⟩ := (restriction (s := s) (L := L)).2 t ht
  have hf : (Set.range fun τ => rhoTw X L ℓ τ v).Finite := hv
  obtain ⟨H, hi, hh⟩ := exists_stabilizer ((rhoTw X L ℓ).comp res) v
    (hf.subset (Set.range_comp_subset_range res (fun τ => rhoTw X L ℓ τ v)))
  refine ⟨H, hi, fun σ => ?_⟩
  rw [← etToBetti_rhoTw X L t ℓ ht _ _ (he σ.val)]
  exact congrArg (etToBetti X L t ℓ ht) (hh σ)

variable {X} {U : SchFT k}

include ht in
/-- Reduction of the ℓ-adic image inclusion to a Betti calculation for
the gauge action of each finite-index subgroup. -/
theorem potential_le_range_of_gauge (j : U ⟶ X)
    (h : ∀ (H : Subgroup (GalAt s)) [H.FiniteIndex] (w : (single U).HB (Sp.pt s) ℂ 2),
      (∀ σ : H, ((etGaugeAt s ℓ σ.val).chi⁻¹ •
        (etGaugeAt s ℓ σ.val).actB (single U) 2) w = w) →
        w ∈ LinearMap.range (pullB (Sp.pt s) ℂ 2 (singleMap j))) :
    potential U L ℓ ≤ LinearMap.range (pull j L ℓ) := by
  intro v hv
  obtain ⟨H, hi, hh⟩ := etToBetti_fixed U L t ℓ ht hv
  exact (etToBetti_mem_range_iff L t ℓ ht j v).mp (h H _ hh)

end Tate.FieldBase

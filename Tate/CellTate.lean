module

public import Tate.GaloisSpan
public import OAI.NumberTheory.Transcendence.MumfordTate.G.FinalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Actual
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale

/-!
# Finite Galois orbits on geometric étale cohomology

For an arbitrary cell, the comparison theorem identifies the finite-orbit
space in degree i with Tate twist a. It is spanned by rational Betti classes
in weight at most 2a whose complexification lies in Hodge filtration a.
The proof uses frames only internally.
-/

@[expose] public section
noncomputable section

namespace Tate

open OAI.NumberTheory.Transcendence
open AlgebraicGeometry Matrix Groups MumfordTate Arith.Local Deep

private theorem transport_orbit_span
    {F : Type*} {U : Type*} {V : Type*} {ι : Type*}
    [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] {S : Set U} {T : Set V}
    (L : U →ₗ[F] V) (hL : Function.Bijective L)
    (A : ι → U → U) (B : ι → V → V)
    (h : ∀ u, (Set.range fun σ => A σ u).Finite ↔ u ∈ Submodule.span F S)
    (hA : ∀ σ u, L (A σ u) = B σ (L u)) (hS : L '' S = T) (v : V) :
    (Set.range fun σ => B σ v).Finite ↔ v ∈ Submodule.span F T := by
  obtain ⟨u, rfl⟩ := hL.surjective v
  have hr : Set.range (fun σ => B σ (L u)) = L '' Set.range (fun σ => A σ u) := by
    rw [← Set.range_comp']
    exact congrArg Set.range (funext fun σ => (hA σ u).symm)
  rw [hr, Set.finite_image_iff hL.injective.injOn, h, ← hS, ← Submodule.map_span]
  exact ⟨fun hu => Submodule.mem_map_of_mem hu, fun ⟨w, hw, e⟩ => hL.injective e ▸ hw⟩

variable {k : Type} [Field k] {s : k →+* ℂ} {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Galois transport on the geometric fiber, with the a-th cyclotomic twist. -/
def cellTateAction (Y : Cell (SchFT k)) (hs : LandsIn s K)
    (ℓ : Nat.Primes) (i a : ℤ) (σ : GK K) :
    Module.End ℚ_[ℓ] ((Y.bch (Sp.map hs.qbar_of_nf.lift)).ET ℓ i) :=
  ((cycQ ℓ σ.val).val : ℚ_[ℓ]) ^ a •
    (Y.geomAlong σ.val (s := hs.qbar_of_nf.lift) (t := hs.qbar_of_nf.lift)
      (fun x => (mem_GK K).mp σ.2 _ (hs.mem x))).pullET ℓ i

private theorem hodge_iff_filtrations {Y : Cell (SchFT k)} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] {r : Y.Frames s i n}
    {pp : PP} {hs : LandsIn s K} {M : MHS n}
    (c : ActualCell pp hs r) (a : ℤ)
    (hm : ((r.sys pp K).tateTwist (tateSys.base bot_le) a).HasMHS RI.hod M)
    (x : Y.HB (Sp.pt s) ℚ i) :
    M.IsHodge (vecMap (algebraMap ℚ ℂ) (r.b.equivFun x)) ↔
      x ∈ Y.W s ℚ i (2 * a) ∧ Y.castB (Sp.pt s) i ℚ ℂ x ∈ Y.F s i a := by
  have ht : (tateSys.base (bot_le : ⊥ ≤ K)).TateAction RI.hod := tateSys_tateAction
  have hb : r.B (vecMap (algebraMap ℚ ℂ) (r.b.equivFun x)) =
      Y.castB (Sp.pt s) i ℚ ℂ x := r.B_repr x
  rw [MHS.IsHodge, and_iff_right (isRationalPoint_vecMap _), ← hm.W_eq, ← hm.F_eq,
    ht.tateTwist_W, ht.tateTwist_F, zero_add, zero_add, c.weight, (c.filtration a).1,
    vecMap_mem_vecSpan_iff, Submodule.mem_comap, Submodule.mem_comap,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hb]

/-- For every prime, degree and Tate twist, finite Galois orbits on the
geometric fiber of a cell are detected by the span of rational Hodge classes.
The pair i = 2 and a = 1 gives the comparison needed for divisors. -/
theorem cell_finite_orbit_iff_hodge_span {pp : PP}
    (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys)
    (Y : Cell (SchFT k)) (hs : LandsIn s K) (ℓ : Nat.Primes) (i a : ℤ)
    (v : (Y.bch (Sp.map hs.qbar_of_nf.lift)).ET ℓ i) :
    (Set.range fun σ => cellTateAction Y hs ℓ i a σ v).Finite ↔
      v ∈ Submodule.span ℚ_[ℓ] (Y.geomEtLift hs.qbar_of_nf ℓ i ''
        {x | x ∈ Y.W s ℚ i (2 * a) ∧ Y.castB (Sp.pt s) i ℚ ℂ x ∈ Y.F s i a}) := by
  obtain ⟨m, ⟨r⟩⟩ := app.frames.fin Y s i
  have c := app.cell hs r
  let t : Sys K Unit := tateSys.base bot_le
  let Z := (r.sys pp K).tateTwist t a
  have ht : Geometric pp K t := g.base g.tate bot_le
  have hz : Geometric pp K Z := (g.tens K).tateTwist c.geometric ht a
  have hc := g.comparison Z hz
  obtain ⟨M, hm⟩ := hc.mhs
  let e := Y.geomEtLift hs.qbar_of_nf ℓ i
  let b := fun j => e (r.b j)
  let L := Fintype.linearCombination ℚ_[ℓ] b
  have hL : Function.Bijective L := (c.action ℓ 1).1.bijective_linearCombination
  refine transport_orbit_span L hL (fun σ w => (Z.rhoAdic ℓ σ).val *ᵥ w)
    (fun σ w => cellTateAction Y hs ℓ i a σ w)
    (hc.toComparison.finite_orbit_iff_hodge_span hm ℓ) ?_ ?_ v
  · intro σ w
    obtain ⟨_, hσ, A⟩ := c.action ℓ σ
    have hρ : (Z.rhoAdic ℓ σ).val =
        ((cycQ ℓ σ.val).val : ℚ_[ℓ]) ^ a • ((r.sys pp K).rhoAdic ℓ σ).val := by
      dsimp only [Z, t]
      rw [(g.etale _ c.geometric).tateTwist_rhoAdic (g.etale _ ht),
        RSys.base_rhoAdic, tateSys_rhoAdic, gl_smul_val, Units.val_zpow_eq_zpow_val]
      rfl
    rw [hρ, smul_mulVec, map_smul, ← A.linearCombination, cellTateAction, LinearMap.smul_apply]
    simp only [L, b, e, Fintype.linearCombination_apply, map_sum, map_smul]
  · have he (x : Y.HB (Sp.pt s) ℚ i) :
        L (vecMap (algebraMap ℚ ℚ_[ℓ]) (r.b.equivFun x)) = e x := by
      change (∑ j, algebraMap ℚ ℚ_[ℓ] (r.b.equivFun x j) • e (r.b j)) = e x
      simp_rw [← e.map_smulₛₗ]
      rw [← map_sum, r.b.sum_equivFun]
    rw [Set.image_image]
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := r.b.equivFun.surjective w
      exact ⟨x, (hodge_iff_filtrations c a hm x).mp hw, (he x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hodge_iff_filtrations c a hm x).mpr hx, he x⟩

end Tate

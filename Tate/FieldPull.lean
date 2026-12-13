module

public import Tate.FieldDescent

/-!
# Pullback of divisor classes and comparison

A morphism over k induces a morphism between the geometric fibers. Pullback
on degree-two cohomology commutes with the twisted Galois action, the Kummer
class map, and the lift of rational Betti classes to ℓ-adic cohomology.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open Arith.Local Cell Deep MumfordTate.Spec

variable {k : Type} [Field k] {U X : SchFT k} (j : U ⟶ X)
  (L : Type) [Field L] [Algebra k L]

/-- The morphism of schemes induced by j after scalar extension to L. -/
def barMap : (bar U L).X ⟶ (bar X L).X :=
  (j.baseChange (Sp.map (algebraMap k L))).hom

theorem barMap_isPullback :
    IsPullback (barMap j L) (cart U L).hom (cart X L).hom j.hom :=
  (SFT.comm_baseChange j (Sp.map (algebraMap k L))).pb.flip

@[reassoc] theorem barMap_cart :
    barMap j L ≫ (cart X L).hom = (cart U L).hom ≫ j.hom :=
  (barMap_isPullback j L).w

@[reassoc] theorem barMap_π : barMap j L ≫ (bar X L).π = (bar U L).π :=
  (j.baseChange (Sp.map (algebraMap k L))).over

@[reassoc] theorem barMap_act (τ : Gal(L/k)) :
    barMap j L ≫ act X L τ = act U L τ ≫ barMap j L :=
  ((SFT.comm_baseChange j (Sp.map (algebraMap k L))).act _ (galois_sq τ)).eq

section Pull

variable (ℓ : Nat.Primes)

/-- Pullback on H² in the coordinates for the Tate twist. -/
def pull : Et.cohomQ (bar X L).X ℓ 2 →ₗ[ℚ_[ℓ]] Et.cohomQ (bar U L).X ℓ 2 :=
  Et.pullQ ℓ 2 (barMap j L)

@[simp] theorem pull_id : pull (𝟙 X) L ℓ = LinearMap.id := by
  rw [pull, barMap, SFT.baseChange_id, SFT.id_hom, Et.pullQ, Et.pullTower_id, ATower.Hom.id_rat]

theorem pull_comp {V : SchFT k} (i : V ⟶ U) :
    pull (i ≫ j) L ℓ = pull i L ℓ ∘ₗ pull j L ℓ := by
  simp only [pull, barMap, SFT.baseChange_comp, SFT.comp_hom, Et.pullQ,
    Et.pullTower_comp, ATower.Hom.comp_rat]

theorem pull_rhoTw (τ : Gal(L/k)) (v) :
    pull j L ℓ (rhoTw X L ℓ τ v) = rhoTw U L ℓ τ (pull j L ℓ v) := by
  have h := congrArg (Et.pullQ ℓ 2) (barMap_act j L τ)
  simp only [Et.pullQ, Et.pullTower_comp, ATower.Hom.comp_rat] at h
  rw [rhoTw_apply, rhoTw_apply, map_smul]
  exact congrArg (fun y => ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • y) (DFunLike.congr_fun h v)

theorem pull_potential {v} (hv : v ∈ potential X L ℓ) :
    pull j L ℓ v ∈ potential U L ℓ := by
  have h : (Set.range fun τ => rhoTw X L ℓ τ v).Finite := hv
  refine (h.image (pull j L ℓ)).subset ?_
  rintro _ ⟨τ, rfl⟩
  exact ⟨_, Set.mem_range_self τ, pull_rhoTw j L ℓ τ v⟩

end Pull

variable (t : L →+* ℂ) (ℓ : Nat.Primes)

section Chern

variable [IsAlgClosed L]

theorem pull_c1Z (M : (bar X L).X.Line) :
    Et.pullZ ℓ 2 (barMap j L) (c1Z (bar X L) t ℓ M) =
      c1Z (bar U L) t ℓ ((barMap j L).lineMap M) := by
  refine ATower.Lim.ext fun n => ?_
  change Et.pullH (ZMod (ℓ.val ^ n)) (barMap j L) 2 (c1Z (bar X L) t ℓ M n) = _
  rw [c1Z_apply, c1Z_apply, KummerRoot.pull_c1, ← KummerRoot.pull_comp, barMap_π]

theorem pull_c1Q (M : (bar X L).X.Line) :
    pull j L ℓ (c1Q (bar X L) t ℓ M) = c1Q (bar U L) t ℓ ((barMap j L).lineMap M) := by
  unfold pull c1Q
  rw [Et.pullQ, ATower.Hom.rat_toRat, ← pull_c1Z j L t ℓ]

theorem pull_divisorSpan {v} (hv : v ∈ divisorSpan X L t ℓ) :
    pull j L ℓ v ∈ divisorSpan U L t ℓ := by
  have h : divisorSpan X L t ℓ ≤ (divisorSpan U L t ℓ).comap (pull j L ℓ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, rfl⟩
    change pull j L ℓ (c1Q (bar X L) t ℓ M) ∈ divisorSpan U L t ℓ
    rw [pull_c1Q]
    exact Submodule.subset_span (Set.mem_range_self _)
  exact h hv

theorem pull_groundSpan {v} (hv : v ∈ groundSpan X L t ℓ) :
    pull j L ℓ v ∈ groundSpan U L t ℓ := by
  have h : groundSpan X L t ℓ ≤ (groundSpan U L t ℓ).comap (pull j L ℓ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, rfl⟩
    change pull j L ℓ (c1Q (bar X L) t ℓ ((cart X L).hom.lineMap M)) ∈ groundSpan U L t ℓ
    rw [pull_c1Q, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      barMap_cart, Scheme.Hom.comp_lineMap]
    exact Submodule.subset_span ⟨j.hom.lineMap M, rfl⟩
  exact h hv

end Chern

variable {s : k →+* ℂ} (ht : t.comp (algebraMap k L) = s)

theorem bettiBase_pullB (R : Type) [CommRing R] (i : ℤ) (x) :
    bettiBase U L t ht R i (Cell.pullB (Sp.pt s) R i (singleMap j) x) =
      Cell.pullB (Sp.pt t) R i (singleMap (j.baseChange (Sp.map (algebraMap k L))))
        (bettiBase X L t ht R i x) :=
  ((Along.comm_singleCart (SFT.comm_baseChange j _)).pullB R i (Geo.hol_pt_comp ht) x).symm

attribute [local implicit_reducible] SFT.forget

/-- The geometric étale pullback of a compared rational Betti class is the
comparison of its Betti pullback. -/
theorem pull_etLift [ArtinKit] [IsAlgClosed L] (x) :
    pull j L ℓ (etLift X L t ℓ ht x) =
      etLift U L t ℓ ht (Cell.pullB (Sp.pt s) ℚ 2 (singleMap j) x) := by
  rw [etLift_apply, etLift_apply, bettiBase_pullB, BET_pullB]
  have h := singleEtTowerX_pullEtTowerX (SFT.forget _) ℓ 2
    (j.baseChange (Sp.map (algebraMap k L)))
  have e := DFunLike.congr_fun (congrArg ATower.Hom.rat h)
    ((single (bar X L)).BET (Sp.pt t) ℓ 2 (bettiBase X L t ht ℚ 2 x))
  simp only [ATower.Hom.comp_rat, LinearMap.comp_apply] at e
  exact e.symm

end Tate.FieldBase

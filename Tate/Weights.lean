module

public import Tate.FieldPull
public import Tate.NumberField
public import OAI.NumberTheory.Transcendence.Arith.Relative
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Lowest

/-!
# Lifting finite-orbit classes by the lowest weight

Over a number field, comparison for mixed cohomology puts finite-orbit
classes of H²(1) in the span of rational Betti classes of weight at most
two. On the interior of a smooth projective pair these classes come from
the compactification. This step gives a lift in cohomology. Controlling
the Galois orbit of the lift is a separate use of semisimplicity.
-/

public section
noncomputable section

namespace Tate.FieldBase

open OAI.NumberTheory.Transcendence AlgebraicGeometry CategoryTheory
open Arith.Local Cell Deep Groups MumfordTate MumfordTate.H MumfordTate.H.CI

attribute [local instance] qbAlg

variable {K : IntermediateField ℚ ℂ} [NumberField K] {pp : PP}

local notation "sK" => algebraMap K ℂ
local notation "sAlg" => algebraMap qbar ℂ

private theorem rhoTw_singleEquiv (X : SchFT K) (ℓ : Nat.Primes) (σ : GK K) (v) :
    rhoTw X qbar ℓ (GKEquiv K σ) (Fiber.singleEquiv X ℓ 2 v) =
      Fiber.singleEquiv X ℓ 2
        (cellTateAction (single X) (LandsIn.val (K := K)) ℓ 2 1 σ v) := by
  erw [singleEquiv_cellTateAction X ℓ σ v, Tate.rhoTw_apply]
  rfl

variable [ArtinKit]

/-- The weight bound holds without a properness hypothesis on X. -/
theorem potential_le_weight_span (X : SchFT K) (ℓ : Nat.Primes)
    (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys) :
    potential X qbar ℓ ≤ Submodule.span ℚ_[ℓ]
      (etLift X qbar sAlg ℓ (s := sK) rfl '' ((single X).W sK ℚ 2 2 : Set _)) := by
  intro v hv
  let e := Fiber.singleEquiv X ℓ 2
  obtain ⟨w, rfl⟩ := e.surjective v
  have hf : (Set.range fun τ => rhoTw X qbar ℓ τ (e w)).Finite := hv
  have hc : (Set.range fun σ =>
      cellTateAction (single X) (LandsIn.val (K := K)) ℓ 2 1 σ w).Finite := by
    apply (Set.finite_image_iff e.injective.injOn).mp
    refine hf.subset ?_
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨GKEquiv K σ, rhoTw_singleEquiv X ℓ σ w⟩
  have h := (cell_finite_orbit_iff_hodge_span app g (single X)
    (LandsIn.val (K := K)) ℓ 2 1 w).mp hc
  have he := Submodule.mem_map_of_mem (f := e.toLinearMap) h
  erw [Submodule.map_span, Set.image_image] at he
  refine Submodule.span_mono ?_ he
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ?_, (singleEquiv_geomEtLift X ℓ 2 x).symm⟩
  have hw := hx.1
  rw [mul_one] at hw
  exact hw

variable {U X : SchFT K}

/-- A Betti lifting criterion for finite-orbit vectors on the geometric fiber. -/
theorem potential_le_range_of_weight (j : U ⟶ X) (ℓ : Nat.Primes)
    (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys)
    (h : (single U).W sK ℚ 2 2 ≤ LinearMap.range (pullB (Sp.pt sK) ℚ 2 (singleMap j))) :
    potential U qbar ℓ ≤ LinearMap.range (pull j qbar ℓ) := by
  refine (potential_le_weight_span U ℓ app g).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, rfl⟩ := h hx
  exact ⟨_, pull_etLift j qbar sAlg ℓ (s := sK) rfl y⟩

variable [Geo.Lowest]

/-- Every finite-orbit class on the interior lifts to the compactification. -/
theorem potential_le_range_sn (B : SNC K) (ℓ : Nat.Primes)
    (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys) :
    potential B.U qbar ℓ ≤ LinearMap.range (pull B.j qbar ℓ) :=
  potential_le_range_of_weight B.j ℓ app g (Geo.Lowest.sn sK B ℚ 2).le

/-- More generally, removing a closed subset of a smooth quasi-projective
scheme creates no finite-orbit class outside the image of restriction. -/
theorem potential_le_range_open [Smooth X.π] [IsQuasiProjective X.π]
    (j : U ⟶ X) [IsOpenImmersion j.hom] (ℓ : Nat.Primes)
    (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys) :
    potential U qbar ℓ ≤ LinearMap.range (pull j qbar ℓ) :=
  potential_le_range_of_weight j ℓ app g (Geo.Lowest.qp sK j ℚ 2)

end Tate.FieldBase

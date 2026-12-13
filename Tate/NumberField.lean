module

public import Tate.CellTate
public import Tate.HodgeSpan

/-!
# The Tate conjecture for divisors over a number field, conditional assembly

The two inputs on period systems and the analytic instances are explicit here.
No restriction on the coefficient prime, the dimension or the connectedness of
the smooth projective scheme is needed.
-/

public section
noncomputable section

namespace Tate

open CategoryTheory OAI.NumberTheory.Transcendence AlgebraicGeometry
open Arith.Local MumfordTate MumfordTate.H MumfordTate.H.CI Cell Deep Groups

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K) (ℓ : Nat.Primes)

local notation "sK" => algebraMap K ℂ

/-- Geometric transport intertwines the action on a cell twisted by one
and the twisted pullback on the actual geometric fiber. -/
theorem singleEquiv_cellTateAction (σ : GK K) (v) :
    Fiber.singleEquiv X ℓ 2
      (cellTateAction (single X) (LandsIn.val (K := K)) ℓ 2 1 σ v) =
    rhoTw X ℓ σ (Fiber.singleEquiv X ℓ 2 v) := by
  rw [cellTateAction, LinearMap.smul_apply, zpow_one]
  exact singleEquiv_twisted X ℓ σ v

variable {pp : PP} (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys)
  [Geo.Mixed] [Smooth X.π] [IsProjective X.π]

include app g

private theorem orbits_cell (v : (CellGal.bar (single X)).ET ℓ 2) :
    Fiber.singleEquiv X ℓ 2 v ∈ potential X ℓ ↔
      v ∈ Submodule.span ℚ_[ℓ] ((single X).geomEtLift
        (LandsIn.val (K := K)).qbar_of_nf ℓ 2 '' (rationalF1 X sK : Set _)) := by
  let e := Fiber.singleEquiv X ℓ 2
  have hr : Set.range (fun σ => rhoTw X ℓ σ (e v)) =
      e '' Set.range (fun σ => cellTateAction (single X) (LandsIn.val (K := K)) ℓ 2 1 σ v) := by
    erw [← Set.range_comp']
    exact congrArg Set.range (funext fun σ => (singleEquiv_cellTateAction X ℓ σ v).symm)
  have hset : {x | x ∈ (single X).W sK ℚ 2 (2 * 1) ∧
      (single X).castB (Sp.pt sK) 2 ℚ ℂ x ∈ (single X).F sK 2 1} =
      (rationalF1 X sK : Set _) := by
    rw [mul_one]
    exact Set.ext (fun x => (mem_rationalF1_iff_weight_hodge X sK x).symm)
  change (Set.range fun σ => rhoTw X ℓ σ (e v)).Finite ↔ _
  erw [hr, Set.finite_image_iff e.injective.injOn,
    cell_finite_orbit_iff_hodge_span app g (single X) (LandsIn.val (K := K)) ℓ 2 1 v,
    hset]
  rfl

variable [ArtinKit] [Betti.AnRegular] [PeriodRelations.Picard.ChernLaws]
  [Analytic.Connectivity] [PeriodRelations.Picard.Algebraization]

/-- Geometric Tate for divisors at every prime, given the comparison inputs. -/
theorem geometric_of_comparison : potential X ℓ = divisorSpan X ℓ := by
  have : Smooth (Fiber.bar X).π :=
    MorphismProperty.of_isPullback (Fiber.cart X).pb inferInstance
  have : IsProjective (Fiber.bar X).π :=
    MorphismProperty.of_isPullback (Fiber.cart X).pb inferInstance
  ext v
  obtain ⟨w, rfl⟩ := (Fiber.singleEquiv X ℓ 2).surjective v
  have h : (Submodule.span ℚ_[ℓ] ((single X).geomEtLift
      (LandsIn.val (K := K)).qbar_of_nf ℓ 2 '' (rationalF1 X sK : Set _))).map
      (Fiber.singleEquiv X ℓ 2).toLinearMap = divisorSpan X ℓ := by
    erw [Submodule.map_span, Set.image_image]
    exact geomEtLift_rationalF1 X ℓ
  erw [orbits_cell X ℓ app g, ← h, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rfl

/-- Arithmetic Tate for divisors with the same inputs. -/
theorem arithmetic_of_comparison (v : Et.cohomQ (Fiber.bar X).X ℓ 2) :
    v ∈ groundSpan X ℓ ↔ ∀ σ : GK K, rhoTw X ℓ σ v = v := by
  have : IsProjective (Fiber.bar X).π :=
    MorphismProperty.of_isPullback (Fiber.cart X).pb inferInstance
  have := IsProjective.isQuasiProjective (Fiber.bar X).π
  exact arithmetic_of_potential X ℓ (geometric_of_comparison X ℓ app g).le v

end Tate

module

public import Tate.HodgeBase
public import Tate.Descent

/-! # The image of rational Hodge classes under étale comparison -/

public section
noncomputable section

namespace Tate

open OAI.NumberTheory.Transcendence AlgebraicGeometry
open Arith.Local MumfordTate MumfordTate.H MumfordTate.H.CI Cell Deep

/-- Extending the final span to a larger coefficient field absorbs any rational
linear combinations taken before applying the comparison map. -/
theorem span_image_rat_span {U V E : Type*} [Field E] [CharZero E]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V] [Module E V]
    [IsScalarTower ℚ E V] (f : U →ₗ[ℚ] V) (S : Set U) :
    Submodule.span E (f '' (Submodule.span ℚ S : Set U)) = Submodule.span E (f '' S) := by
  rw [← Submodule.map_coe, Submodule.map_span, Submodule.span_span_of_tower]

variable [ArtinKit] [Betti.AnRegular] [PeriodRelations.Picard.ChernLaws]
  [Analytic.Connectivity] [PeriodRelations.Picard.Algebraization]

/-- Under Artin comparison over the algebraic closure, rational Hodge classes
generate precisely the Kummer span after extension to ℚℓ. -/
theorem comparison_rationalF1 (Y : SchFT qbar) [Smooth Y.π] [IsProjective Y.π]
    [Geo.HodgeComparison] (ℓ : Nat.Primes) :
    Submodule.span ℚ_[ℓ] ((fun x => singleETX (SFT.forget _) ℓ 2 Y
      ((single Y).BET (Sp.pt (algebraMap qbar ℂ)) ℓ 2 x)) ''
        (rationalF1 Y (algebraMap qbar ℂ) : Set _)) =
    Submodule.span ℚ_[ℓ] (Set.range (c1Q Y ℓ)) := by
  let f := ((singleETX (SFT.forget _) ℓ 2 Y).toLinearMap.restrictScalars ℚ).comp
    ((single Y).BET (Sp.pt (algebraMap qbar ℂ)) ℓ 2)
  have h : f ∘ bettiC1 Y (algebraMap qbar ℂ) = c1Q Y ℓ := by
    ext L
    rw [Function.comp_apply, bettiC1_eq_castB]
    exact single_BET_c1 Y ℓ L
  change Submodule.span ℚ_[ℓ] (f '' _) = _
  rw [rational_lefschetz, span_image_rat_span, ← Set.range_comp, h]
  rfl

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K)
  [Smooth (Fiber.bar X).π] [IsProjective (Fiber.bar X).π] [Geo.Mixed]

/-- The comparison on a cell, followed by the equivalence with ordinary
étale cohomology, carries the rational filtration step to generators of
the divisor span. -/
theorem geomEtLift_rationalF1 (ℓ : Nat.Primes) :
    Submodule.span ℚ_[ℓ] ((fun x : (single X).HB (Sp.pt (algebraMap K ℂ)) ℚ 2 => Fiber.singleEquiv X ℓ 2
      ((single X).geomEtLift (LandsIn.val (K := K)).qbar_of_nf ℓ 2 x)) ''
        (rationalF1 X (algebraMap K ℂ) : Set _)) =
    divisorSpan X ℓ := by
  let f := fun x => singleETX (SFT.forget _) ℓ 2 (Fiber.bar X)
    ((single (Fiber.bar X)).BET (Sp.pt (algebraMap qbar ℂ)) ℓ 2 x)
  have h : (fun x => Fiber.singleEquiv X ℓ 2
      ((single X).geomEtLift (LandsIn.val (K := K)).qbar_of_nf ℓ 2 x)) =
      f ∘ bettiBase X ℚ 2 := funext (singleEquiv_geomEtLift X ℓ 2)
  erw [h, Set.image_comp, bettiBase_rationalF1]
  exact comparison_rationalF1 (Fiber.bar X) ℓ

end Tate

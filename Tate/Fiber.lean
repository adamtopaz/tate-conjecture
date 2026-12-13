module

public import Tate.Twist
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import all OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber

/-! # Passing from a single cell to the geometric fiber of a scheme -/

public section
noncomputable section

namespace Tate

open OAI.NumberTheory.Transcendence AlgebraicGeometry
open Arith.Local MumfordTate MumfordTate.H MumfordTate.H.CI Cell Deep

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K) (ℓ : Nat.Primes)

/-- Compute the change of model on the geometric fiber. -/
theorem singleEquiv_apply (i : ℤ) (v) :
    Fiber.singleEquiv X ℓ i v =
      singleETX (SFT.forget _) ℓ i (Fiber.bar X)
        (pullETX (SFT.forget _) ℓ i
          (mapSingleIso (SFT.baseChangeFunctor (Sp.map (inclQbar K).toRingHom)) X).inv v) := by
  rfl

/-- Moving the Betti base point from K to its algebraic closure. -/
@[expose] def bettiBase (R : Type) [CommRing R] (i : ℤ) :
    (single X).HB (Sp.pt (algebraMap K ℂ)) R i ≃ₗ[R]
      (single (Fiber.bar X)).HB (Sp.pt (algebraMap qbar ℂ)) R i :=
  (Along.isCart_singleCart (Fiber.cart X)).pullBEquiv R i
    (LandsIn.val (K := K)).qbar_of_nf.pt_lift

theorem bettiBase_apply (R : Type) [CommRing R] (i : ℤ) (x) :
    bettiBase X R i x =
      (Along.singleCart (Fiber.cart X)).pullB R i
        (LandsIn.val (K := K)).qbar_of_nf.pt_lift x := rfl

/-- Artin comparison after passing to the geometric fiber agrees with the
lift used to specify the Galois action on a cell. -/
theorem singleEquiv_geomEtLift [ArtinKit] (i : ℤ) (x) :
    Fiber.singleEquiv X ℓ i
      ((single X).geomEtLift (LandsIn.val (K := K)).qbar_of_nf ℓ i x) =
        singleETX (SFT.forget _) ℓ i (Fiber.bar X)
          ((single (Fiber.bar X)).BET (Sp.pt (algebraMap qbar ℂ)) ℓ i
            (bettiBase X ℚ i x)) := by
  refine (singleEquiv_apply X ℓ i _).trans ?_
  erw [bettiBase_apply, Fiber.cart, Along.singleCart_bc, Along.pullB_lcomp, BET_pullB]
  rfl

end Tate

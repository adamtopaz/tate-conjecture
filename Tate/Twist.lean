module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber

/-!
# The Tate twist on geometric étale cohomology

We use the action by pullback on the geometric fiber, multiplied by the
cyclotomic character. A choice of compatible roots of unity identifies
the underlying vector space with untwisted cohomology.
-/

@[expose] public section
noncomputable section

namespace Tate

open OAI.NumberTheory.Transcendence AlgebraicGeometry
open Arith.Local MumfordTate.H MumfordTate.H.CI

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K) (ℓ : Nat.Primes)

/-- The Galois representation on H² of the geometric fiber with twist (1). -/
def rhoTw : GK K →* Module.End ℚ_[ℓ] (Et.cohomQ (Fiber.bar X).X ℓ 2) where
  toFun g := ((cycQ ℓ g.val).val : ℚ_[ℓ]) • Fiber.rhoHom X ℓ 2 g
  map_one' := by
    simp only [Subgroup.coe_one, map_one, Units.val_one, PadicInt.coe_one, one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul, PadicInt.coe_mul,
      LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    rw [mul_comm]

theorem rhoTw_apply (g : GK K) (x) :
    rhoTw X ℓ g x = ((cycQ ℓ g.val).val : ℚ_[ℓ]) • Fiber.rho X ℓ 2 g x := by
  rw [← Fiber.rhoHom_apply]
  rfl

/-- The single-cell identification intertwines both twisted actions. -/
theorem singleEquiv_twisted (g : GK K) (x) :
    Fiber.singleEquiv X ℓ 2
      (((cycQ ℓ g.val).val : ℚ_[ℓ]) • CellGal.rho (Cell.single X) ℓ 2 g x) =
        rhoTw X ℓ g (Fiber.singleEquiv X ℓ 2 x) := by
  rw [map_smul, Fiber.singleEquiv_rho, rhoTw_apply]

end Tate

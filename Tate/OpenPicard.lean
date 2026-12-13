module

public import Tate.Neron
public import Tate.Boundary

/-!
# The Picard quotient for smooth quasi-projective schemes

`PicQ Y` denotes the Picard group of Y modulo its maximal divisible
subgroup. This is an integral quotient. Scalar extension to ℚℓ is
explicit. We use no identification with algebraic equivalence on
the open variety.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Cell PeriodRelations.Picard MumfordTate MumfordTate.Spec
open scoped TensorProduct

variable {k : Type} [Field k] (U : SchFT k) (L : Type) [Field L] [Algebra k L]
    [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)
    [CharZero k] [Algebra.EssFiniteType ℚ k] [Algebra.IsAlgebraic k L]
    [Smooth U.π] [IsQuasiProjective U.π]
    [ArchTateTheory] [ArtinKit] [Geo.Mixed] [EtTate]
    [Betti.AnRegular] [Betti.Poincare] [KunB] [Cube.BettiPair] [Resolution]
    [ChernLaws] [Kernels] [Analytic.Connectivity] [Algebraization]

/-- On a smooth quasi-projective scheme the geometric Picard quotient,
after extending scalars, realizes precisely the potential Tate classes. -/
def picQEquivPotential (sp : Specialization) :
    ℚ_[ℓ] ⊗[ℤ] PicQ (bar U L) ≃ₗ[ℚ_[ℓ]] potential U L ℓ :=
  (LinearEquiv.ofInjective _ (picQCycle_injective (bar U L) t ℓ)).trans
    (LinearEquiv.ofEq _ _ ((range_picQCycle (bar U L) t ℓ).trans
      (geometric_open_of_specialization L t ℓ U sp).symm))

theorem picQEquivPotential_apply (sp : Specialization) (x : ℚ_[ℓ] ⊗[ℤ] PicQ (bar U L)) :
    (picQEquivPotential U L t ℓ sp x).val = picQCycle (bar U L) t ℓ x := rfl

theorem picQEquivPotential_clQ (sp : Specialization) (a : ℚ_[ℓ]) (M : (bar U L).X.Line) :
    (picQEquivPotential U L t ℓ sp (a ⊗ₜ[ℤ] clQ (bar U L) M)).val =
      a • c1Q (bar U L) t ℓ M :=
  picQCycle_clQ (bar U L) t ℓ a M

end Tate.FieldBase

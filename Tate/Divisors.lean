module

public import Tate.IntegralTate
public import Tate.NumberField
import Tate.Geometry
import Tate.Specialization

/-!
# The Tate conjecture for divisors in characteristic zero

Let k be a finitely generated field of characteristic zero and L an algebraic
closure. An embedding t of L into ℂ chooses coordinates on the Tate line.
The results hold for every t and every prime ℓ.

* `FieldBase.geometric` and `FieldBase.arithmetic` give the rational statements
  for smooth projective schemes. The versions with suffix `_open` apply to
  smooth quasi-projective schemes.
* `FieldBase.geometric_integral` and its open version retain torsion.
* `FieldBase.neronSeveri` and `FieldBase.neronSeveri_integral` characterize
  the cycle isomorphism by its values on line bundles.

All comparison results are supplied in this module. No input is installed as
a global instance.
-/

namespace Tate

open OAI.NumberTheory.Transcendence AlgebraicGeometry CategoryTheory
open Arith.Local MumfordTate PeriodRelations.Picard
open scoped TensorProduct

local instance : ArtinKit := Inputs.artin
local instance : Betti.AnRegular := Inputs.regular
local instance : ChernLaws := Inputs.chern
local instance : Analytic.Connectivity := Inputs.connectivity
local instance : Algebraization := Inputs.algebraization
local instance : Kernels := Inputs.kernels
local instance : ArchTateTheory := Inputs.archTate
local instance : EtTate := Inputs.etTate

namespace FieldBase

variable {k : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℚ k]
    (X : SchFT k) (L : Type) [Field L] [Algebra k L]
    [IsAlgClosed L] [Algebra.IsAlgebraic k L] (t : L →+* ℂ) (ℓ : Nat.Primes)

include k in
/-- The embedding parameter used to describe the Kummer classes exists. -/
public theorem exists_complex_embedding : Nonempty (L →+* ℂ) :=
  exists_embedding (k := k) L Inputs.specialization

variable [Smooth X.π]

section Projective

variable [IsProjective X.π]
local instance : Geo.HodgeComparison := Inputs.hodge

/-- Geometric Tate for divisors. Finite orbits are precisely the rational
ℓ-adic span of geometric first Chern classes. -/
public theorem geometric :
    potential X L ℓ = divisorSpan X L t ℓ :=
  geometric_of_specialization X L t ℓ Inputs.specialization

/-- Arithmetic Tate for divisors. The fixed subspace is the rational
ℓ-adic span of classes of line bundles on X itself. -/
public theorem arithmetic (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ groundSpan X L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw X L ℓ τ v = v :=
  arithmetic_of_specialization X L t ℓ Inputs.specialization v

/-- Integral geometric Tate for divisors, including ℓ-primary torsion. -/
public theorem geometric_integral :
    potentialZ X L ℓ = divisorSpanZ X L t ℓ :=
  geometric_integral_of_specialization X L t ℓ Inputs.specialization

/-- The geometric cycle isomorphism over ℚℓ. -/
public theorem neronSeveri :
    ∃! e : ℚ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℚ_[ℓ]] potential X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clNS (bar X L) M)).val = c1Q (bar X L) t ℓ M :=
  existsUnique_nsEquivPotential X L t ℓ Inputs.specialization

/-- The geometric cycle isomorphism over ℤℓ. -/
public theorem neronSeveri_integral :
    ∃! e : ℤ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clNS (bar X L) M)).val = c1Z (bar X L) t ℓ M :=
  existsUnique_nsEquivPotentialZ X L t ℓ Inputs.specialization

end Projective

local instance : Geo.Mixed := Inputs.mixed
local instance : Resolution := Inputs.resolution
local instance : Betti.Poincare := Inputs.poincare
local instance : Cell.KunB := Inputs.kunB
local instance : Cube.BettiPair := Inputs.bettiPair

/-- Restriction to any open subscheme of a smooth quasi-projective scheme
has image containing every potential Tate class in degree two. -/
public theorem potential_le_range [IsQuasiProjective X.π] {U : SchFT k}
    (j : U ⟶ X) [IsOpenImmersion j.hom] :
    potential U L ℓ ≤ LinearMap.range (pull j L ℓ) :=
  potential_le_range_of_specialization L ℓ j Inputs.specialization

variable [IsQuasiProjective X.π]

/-- Geometric Tate for divisors on a smooth quasi-projective scheme. -/
public theorem geometric_open :
    potential X L ℓ = divisorSpan X L t ℓ :=
  geometric_open_of_specialization L t ℓ X Inputs.specialization

/-- Fixed rational classes are spanned by classes defined over k. -/
public theorem arithmetic_open (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ groundSpan X L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw X L ℓ τ v = v :=
  arithmetic_open_of_specialization L t ℓ X Inputs.specialization v

/-- Integral geometric Tate on a smooth quasi-projective scheme. -/
public theorem geometric_integral_open :
    potentialZ X L ℓ = divisorSpanZ X L t ℓ :=
  geometric_integral_open_of_specialization X L t ℓ Inputs.specialization

/-- The geometric cycle isomorphism from the Picard quotient over ℚℓ. -/
public theorem picard :
    ∃! e : ℚ_[ℓ] ⊗[ℤ] PicQ (bar X L) ≃ₗ[ℚ_[ℓ]] potential X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clQ (bar X L) M)).val = c1Q (bar X L) t ℓ M :=
  existsUnique_picQEquivPotential X L t ℓ Inputs.specialization

/-- The geometric cycle isomorphism from the Picard quotient over ℤℓ. -/
public theorem picard_integral :
    ∃! e : ℤ_[ℓ] ⊗[ℤ] PicQ (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clQ (bar X L) M)).val = c1Z (bar X L) t ℓ M :=
  existsUnique_picQEquivPotentialZ X L t ℓ Inputs.specialization

end FieldBase

section NumberField

open Cell MumfordTate.H MumfordTate.H.CI Deep Groups

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K) (ℓ : Nat.Primes)
    [Smooth X.π] [IsProjective X.π]

local instance : Geo.Mixed := Inputs.mixed

/-- Number-field formulation via Theorem G, with the standard embedded closure. -/
public theorem geometric_numberField : potential X ℓ = divisorSpan X ℓ :=
  geometric_of_comparison X ℓ Inputs.theoremG.applicability Inputs.theoremG.comparison

/-- Ground-field formulation via Theorem G. -/
public theorem arithmetic_numberField (v : Et.cohomQ (Fiber.bar X).X ℓ 2) :
    v ∈ groundSpan X ℓ ↔ ∀ σ : GK K, rhoTw X ℓ σ v = v :=
  arithmetic_of_comparison X ℓ Inputs.theoremG.applicability Inputs.theoremG.comparison v

end NumberField
end Tate

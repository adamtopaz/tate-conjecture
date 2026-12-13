module

import Lean.Elab.Command
import Lean.Util.CollectAxioms
public import Tate.IntegralTate
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison
import OAI.NumberTheory.Transcendence.Proofs.ComparisonAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.ChernClasses
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.PicardAlgebraization
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.HilbertFunctions

/-!
# Apply the original OpenAI aggregate theorems directly

This optional check uses the reductions from the Tate project. It does not
import the local input assembly or the final theorems. Use a separate build
directory and the unmodified upstream sources, as described in docs/inputs.md.
-/

noncomputable section
namespace CheckUpstream

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Arith.Local MumfordTate PeriodRelations.Picard Tate.FieldBase
open scoped TensorProduct

local instance : ArtinKit := ArtinKit.assembled
local instance : Betti.AnRegular := Betti.AnRegular.assembled
local instance : ChernLaws := ChernLaws.assembled
local instance : Analytic.Connectivity := Analytic.Connectivity.assembled
local instance : Algebraization := Algebraization.holds
local instance : Kernels := Kernels.holds
local instance : ArchTateTheory := ArchTateTheory.assembled
local instance : EtTate := EtTate.assembled

variable {k : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℚ k]
  (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] [Algebra.IsAlgebraic k L] (t : L →+* ℂ) (ℓ : Nat.Primes)

include k in
public theorem embedding : Nonempty (L →+* ℂ) :=
  exists_embedding (k := k) L Spec.Specialization.assembled

variable [Smooth X.π]

section Projective
local instance : Geo.HodgeComparison := Geo.HodgeComparison.assembled

/-- The geometric and ground-field statements, with the integral cycle isomorphism. -/
public theorem projective [IsProjective X.π] :
    potential X L ℓ = divisorSpan X L t ℓ ∧
    (∀ v, v ∈ groundSpan X L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw X L ℓ τ v = v) ∧
    potentialZ X L ℓ = divisorSpanZ X L t ℓ ∧
    ∃! e : ℤ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clNS (bar X L) M)).val = c1Z (bar X L) t ℓ M :=
  ⟨geometric_of_specialization X L t ℓ Spec.Specialization.assembled,
    arithmetic_of_specialization X L t ℓ Spec.Specialization.assembled,
    geometric_integral_of_specialization X L t ℓ Spec.Specialization.assembled,
    existsUnique_nsEquivPotentialZ X L t ℓ Spec.Specialization.assembled⟩

end Projective

local instance : Geo.Mixed := Geo.Mixed.assembled
local instance : Resolution := Resolution.assembled
local instance : Betti.Poincare := Betti.Poincare.assembled
local instance : Cell.KunB := Cell.KunB.assembled
local instance : Cube.BettiPair := Cube.BettiPair.assembled

/-- For an open scheme the integral source is the Picard quotient. -/
public theorem quasiProjective [IsQuasiProjective X.π] :
    potential X L ℓ = divisorSpan X L t ℓ ∧
    (∀ v, v ∈ groundSpan X L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw X L ℓ τ v = v) ∧
    potentialZ X L ℓ = divisorSpanZ X L t ℓ ∧
    ∃! e : ℤ_[ℓ] ⊗[ℤ] PicQ (bar X L) ≃ₗ[ℤ_[ℓ]] potentialZ X L ℓ,
      ∀ M, (e (1 ⊗ₜ[ℤ] clQ (bar X L) M)).val = c1Z (bar X L) t ℓ M :=
  ⟨geometric_open_of_specialization L t ℓ X Spec.Specialization.assembled,
    arithmetic_open_of_specialization L t ℓ X Spec.Specialization.assembled,
    geometric_integral_open_of_specialization X L t ℓ Spec.Specialization.assembled,
    existsUnique_picQEquivPotentialZ X L t ℓ Spec.Specialization.assembled⟩

open Lean

run_cmd do
  let env ← getEnv
  for n in [`Tate.Inputs.specialization, `Tate.Inputs.algebraization, `Tate.Inputs.kernels,
      `Tate.FieldBase.geometric, `Tate.FieldBase.geometric_open] do
    if env.contains n then
      throwError "The direct check unexpectedly imports {n}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``Spec.NFBase.assembled, ``Spec.Specialization.assembled,
      ``Spec.Claim.Theorem.assembled, ``embedding, ``projective, ``quasiProjective] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

end CheckUpstream

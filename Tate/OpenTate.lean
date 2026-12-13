module

public import Tate.FieldTate
public import Tate.FieldSemisimple
public import Tate.LiftOrbit
public import Tate.Weights
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density

/-!
# Tate classes on smooth quasi-projective schemes

Restriction need not be surjective on all of H². We require only that
every finite-orbit vector be in its image. Semisimplicity of the source
then gives a finite-orbit lift, and Chern classes commute with restriction.
Over number fields, lowest weight supplies the image inclusion.
-/

public section
noncomputable section

namespace Tate.FieldBase

open OAI.NumberTheory.Transcendence AlgebraicGeometry CategoryTheory
open Arith.Local Cell Deep MumfordTate MumfordTate.Spec MumfordTate.H MumfordTate.H.CI

section Reduction

variable {k : Type} [Field k] {U X : SchFT k} (j : U ⟶ X)
  (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
  (t : L →+* ℂ) (ℓ : Nat.Primes)

/-- Reduction to an image inclusion, a semisimplicity input, and Tate on the source. -/
theorem potential_le_divisorSpan_of_range
    (h : potential U L ℓ ≤ LinearMap.range (pull j L ℓ))
    (hs : Representation.IsSemisimpleRepresentation (rhoTw X L ℓ))
    (ht : potential X L ℓ ≤ divisorSpan X L t ℓ) :
    potential U L ℓ ≤ divisorSpan U L t ℓ := by
  intro v hv
  obtain ⟨w, hw, hf⟩ := lift_finite_orbit (rhoTw X L ℓ) (rhoTw U L ℓ)
    (pull j L ℓ) (pull_rhoTw j L ℓ) hs v (h hv) hv
  rw [← hw]
  exact pull_divisorSpan j L t ℓ (ht (show w ∈ potential X L ℓ from hf))

variable [Algebra.IsAlgebraic k L] [CharZero k] [Algebra.EssFiniteType ℚ k]
    [IsQuasiProjective U.π] [Smooth X.π] [IsProjective X.π]
    [ArchTateTheory] [EtTate] [Geo.HodgeComparison] [ArtinKit]
    [Betti.AnRegular] [PeriodRelations.Picard.ChernLaws] [Analytic.Connectivity]
    [PeriodRelations.Picard.Algebraization]

/-- An image criterion over a finitely generated field of characteristic zero. -/
theorem geometric_of_range (sp : Specialization)
    (h : potential U L ℓ ≤ LinearMap.range (pull j L ℓ)) :
    potential U L ℓ = divisorSpan U L t ℓ := by
  have : IsQuasiProjective (bar U L).π :=
    MorphismProperty.of_isPullback (cart U L).pb inferInstance
  have := sp.frames
  exact le_antisymm (potential_le_divisorSpan_of_range j L t ℓ h
    (semisimple_rhoTw X L t ℓ (sp.assertions k))
    (geometric_of_specialization X L t ℓ sp).le) (divisorSpan_le_potential U L t ℓ)

/-- Descent gives the arithmetic form of the image criterion. -/
theorem arithmetic_of_range (sp : Specialization)
    (h : potential U L ℓ ≤ LinearMap.range (pull j L ℓ))
    (v : Et.cohomQ (bar U L).X ℓ 2) :
    v ∈ groundSpan U L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw U L ℓ τ v = v := by
  have : IsQuasiProjective (bar U L).π :=
    MorphismProperty.of_isPullback (cart U L).pb inferInstance
  exact arithmetic_of_potential U L t ℓ (geometric_of_range j L t ℓ sp h).le v

end Reduction

section NumberField

attribute [local instance] qbAlg

variable {K : IntermediateField ℚ ℂ} [NumberField K] {pp : PP}
    (U : SchFT K) [Smooth U.π] [IsQuasiProjective U.π] (ℓ : Nat.Primes)
    [ArchTateTheory] [EtTate] [Geo.HodgeComparison] [ArtinKit]
    [Betti.AnRegular] [PeriodRelations.Picard.ChernLaws] [Analytic.Connectivity]
    [PeriodRelations.Picard.Algebraization] [Resolution] [Geo.Lowest]

/-- The geometric form for smooth quasi-projective schemes over a number field. -/
theorem geometric_of_lowest (sp : Specialization)
    (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys) :
    potential U qbar ℓ = divisorSpan U qbar (algebraMap qbar ℂ) ℓ := by
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  obtain ⟨B, rfl, -⟩ := SnPair.compactify U
  exact geometric_of_range B.j qbar (algebraMap qbar ℂ) ℓ sp
    (potential_le_range_sn B ℓ app g)

/-- The arithmetic form for smooth quasi-projective schemes over a number field. -/
theorem arithmetic_of_lowest (sp : Specialization)
    (app : ActualSystems pp) (g : G.Final (Geometric pp) tateSys)
    (v : Et.cohomQ (bar U qbar).X ℓ 2) :
    v ∈ groundSpan U qbar (algebraMap qbar ℂ) ℓ ↔
      ∀ τ : Gal(qbar/K), rhoTw U qbar ℓ τ v = v := by
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have : IsQuasiProjective (bar U qbar).π :=
    MorphismProperty.of_isPullback (cart U qbar).pb inferInstance
  exact arithmetic_of_potential U qbar (algebraMap qbar ℂ) ℓ
    (geometric_of_lowest U ℓ sp app g).le v

end NumberField

end Tate.FieldBase

module

public import Tate.FieldAction
public import Tate.Generated
public import OAI.NumberTheory.Transcendence.Groups.Representation.Basic

/-!
# Semisimplicity of the Galois representation on H²(1)

The matrices of the twisted pullback action in a Betti basis realize the
étale slots of the twisted system. The specialization assertion gives
semisimplicity over ℚℓ for every such realization. Transport along the basis
equivalence returns the result on ordinary étale cohomology.
-/

public section
noncomputable section

namespace Tate.FieldBase

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Cell Groups MumfordTate MumfordTate.Spec

variable {k : Type} [Field k] [CharZero k] (X : SchFT k) (L : Type)
  [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]
  [Smooth X.π] [IsProjective X.π] [ArchTateTheory] [ArtinKit] [EtTate]

/-- Semisimplicity over ℚℓ at every prime, given the fieldwise comparison assertions. -/
theorem semisimple_rhoTw [Frames.Existence] (t : L →+* ℂ) (ℓ : Nat.Primes)
    (a : Assertions k) :
    Representation.IsSemisimpleRepresentation (rhoTw X L ℓ) := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  let s := t.comp (algebraMap k L)
  obtain ⟨m, ⟨r⟩⟩ := Frames.Existence.fin (single X) s 2
  obtain ⟨b, -, hb⟩ := exists_twisted_basis X L t ℓ (s := s) rfl r
  have hz := a.valid s _ (generated_twist r 1)
  apply (ssRep_congr (repMatrixEquiv (rhoTw X L ℓ) b)).mpr
  refine hz.absolute ℓ L t rfl _ ?_
  intro σ τ hτ
  apply Units.ext
  rw [twist_et, zpow_one, hb σ τ hτ]
  rfl

end Tate.FieldBase

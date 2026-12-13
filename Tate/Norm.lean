module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber
public import OAI.NumberTheory.Transcendence.Geo.Proj.General
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Galois
import OAI.NumberTheory.Transcendence.Arith.Relative
import Tate.FieldNorm

/-! # Descent of a product of conjugate line bundles over a number field -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.CI

namespace Tate

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- A product of pullbacks of O(1) along a Galois-permuted family is the
pullback of an actual line bundle on the ground scheme, up to isomorphism.
The family may contain repetitions. -/
theorem exists_norm_line (X : SchFT K) {ι : Type} [Fintype ι]
    {P : Type*} [Group P] [Fintype P] (q : GK K →* P)
    (fam : P → ((Fiber.bar X).X ⟶ PSpace ι))
    (hf : ∀ g t, Fiber.act X g ≫ fam t = fam (q g * t)) :
    ∃ L : X.X.Line, ((Fiber.cart X).hom.lineMap L).Isomorphic
      (∏ t, (fam t).lineMap (PSpace.O1 ι)) := by
  let := qbAlg K
  exact FieldBase.exists_norm_line X qbar (q.comp (GKEquiv K).symm.toMonoidHom) fam
    (fun g t => hf ((GKEquiv K).symm g) t)

end Tate

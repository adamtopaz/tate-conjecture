module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Transcendence.Arith.Relative
import Tate.FieldOrbits

/-! # Finite conjugate orbits for the number-field Galois group -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Fiber

namespace Tate

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K)

/-- A projective-space-valued morphism of the geometric fiber descends to
a finite extension. Its conjugate depends only on the restriction of the
Galois automorphism to that extension. -/
theorem finite_projective_orbit {ι : Type} [Finite ι] (f : (bar X).X ⟶ PSpace ι) :
    (Set.range fun g : GK K => act X g ≫ f).Finite := by
  let := qbAlg K
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  refine (FieldBase.finite_projective_orbit X qbar f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨GKEquiv K g, rfl⟩

/-- A finite orbit factors through a finite quotient. A set-theoretic
section of the quotient suffices for both translation identities. -/
theorem exists_orbit_quotient {Y : Scheme.{0}} (f : (bar X).X ⟶ Y)
    (hf : (Set.range fun g : GK K => act X g ≫ f).Finite) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P) (q : GK K →* P) (lift : P → GK K),
      Function.RightInverse lift q ∧
      (∀ g t, act X g ≫ act X (lift t) ≫ f = act X (lift (q g * t)) ≫ f) ∧
      (∀ t g, act X (lift t) ≫ act X g ≫ f = act X (lift (t * q g)) ≫ f) := by
  let := qbAlg K
  have h : (Set.range fun g : Gal(qbar/K) => FieldBase.act X qbar g ≫ f).Finite := by
    refine hf.subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨(GKEquiv K).symm g, rfl⟩
  obtain ⟨P, _, _, q, lift, hr, left, right⟩ := FieldBase.exists_orbit_quotient X qbar f h
  exact ⟨P, inferInstance, inferInstance, q.comp (GKEquiv K).toMonoidHom,
    (GKEquiv K).symm ∘ lift, fun t => hr t, fun g t => left (GKEquiv K g) t,
    fun t g => right t (GKEquiv K g)⟩

end Tate

module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-!
# Finite quotients acting on conjugate maps

The quotient acts on the whole finite orbit of a morphism. Keeping one
index for every element of the quotient, even when several have the same
value on the original morphism, makes left and right translation available
for products of sections and for sums of Chern classes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Fiber

namespace Tate

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K)

/-- A finite orbit factors through a finite quotient. A set-theoretic
section of the quotient suffices for both translation identities. -/
theorem exists_orbit_quotient {Y : Scheme.{0}} (f : (bar X).X ⟶ Y)
    (hf : (Set.range fun g : GK K => act X g ≫ f).Finite) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P) (q : GK K →* P) (lift : P → GK K),
      Function.RightInverse lift q ∧
      (∀ g t, act X g ≫ act X (lift t) ≫ f = act X (lift (q g * t)) ≫ f) ∧
      (∀ t g, act X (lift t) ≫ act X g ≫ f = act X (lift (t * q g)) ≫ f) := by
  classical
  let O := Set.range fun g : GK K => act X g ≫ f
  let tr (g : GK K) (x : O) : O :=
    ⟨act X g ≫ x.val, by
      obtain ⟨h, he⟩ := x.property
      refine ⟨g * h, ?_⟩
      dsimp only at he ⊢
      rw [act_mul, Category.assoc, he]⟩
  have tr_one (x : O) : tr 1 x = x := by
    apply Subtype.ext
    change act X 1 ≫ x.val = x.val
    rw [act_one, Category.id_comp]
  have tr_mul (g h : GK K) (x : O) : tr (g * h) x = tr g (tr h x) := by
    apply Subtype.ext
    change act X (g * h) ≫ x.val = act X g ≫ act X h ≫ x.val
    rw [act_mul, Category.assoc]
  let p : GK K →* Equiv.Perm O := {
    toFun g := {
      toFun := tr g
      invFun := tr g⁻¹
      left_inv x := by rw [← tr_mul, inv_mul_cancel, tr_one]
      right_inv x := by rw [← tr_mul, mul_inv_cancel, tr_one]
    }
    map_one' := Equiv.ext tr_one
    map_mul' g h := Equiv.ext (tr_mul g h)
  }
  let : Fintype O := hf.fintype
  let q := p.rangeRestrict
  obtain ⟨lift, hlift⟩ := p.rangeRestrict_surjective.hasRightInverse
  have section_eq (t) : q (lift t) = t := hlift t
  have fac (g h : GK K) (e : q g = q h) : act X g ≫ f = act X h ≫ f := by
    let x : O := ⟨f, 1, by simp only [act_one, Category.id_comp]⟩
    exact congrArg (fun u : p.range => (u.val x).val) e
  refine ⟨p.range, inferInstance, Fintype.ofFinite _, q, lift, hlift, ?_, ?_⟩
  · intro g t
    rw [← Category.assoc, ← act_mul]
    apply fac
    simp only [map_mul, section_eq]
  · intro t g
    rw [← Category.assoc, ← act_mul]
    apply fac
    simp only [map_mul, section_eq]

end Tate

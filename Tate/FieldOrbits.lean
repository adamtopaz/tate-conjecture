module

public import Tate.FieldAction
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Spread.Along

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

namespace Tate.FieldBase

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]

open CategoryTheory.Limits Spread in
/-- A projective-space-valued morphism of the geometric fiber descends to
a finite extension. Its conjugate depends only on the restriction of the
Galois automorphism to that extension. -/
theorem exists_projective_factor [Algebra.IsAlgebraic k L] {ι : Type} [Finite ι]
    (f : (bar X L).X ⟶ PSpace ι) :
    ∃ E : IntermediateField k L, FiniteDimensional k E ∧
      ∀ g g' : Gal(L/k), g.toAlgHom.comp E.val = g'.toAlgHom.comp E.val →
        act X L g ≫ f = act X L g' ≫ f := by
  classical
  let I := WithTop (Finset L)
  let S := (RingTower.alg k L).spec
  have nb : S.Natural (.const _ (Sp k)) (algBase k L) := by
    intro i j h
    change S.map h ≫ algBase k L i = algBase k L j ≫ 𝟙 _
    rw [Category.comp_id]
    exact algBase_natural k L h
  have hx := Tower.cartesian_const (I := I) X.π
  let D := Tower.pb hx.natural nb
  have : D.Good := (hx.pb_snd nb).good_of_qcqs
    (fun _ => inferInstance) (fun _ => inferInstance)
  have := isFP_PSpace ι
  obtain ⟨i, hi, he⟩ := eventually_stages.mp <| D.descends_map
    (WithTop.coe_ne_top (a := (∅ : Finset L))) (terminal.from (PSpace ι))
    (terminal.from _) f (Subsingleton.elim ..)
  obtain ⟨_, u, hu, -⟩ := he i le_rfl
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  let E := IntermediateField.adjoin k (s : Set L)
  have : FiniteDimensional k E := RingTower.finite_alg k L s
  let T := X.baseChange (Sp.map (algebraMap k E))
  let b := X.cart (Sp.map (algebraMap k E))
  let h : (↑s : I) ≤ ⊤ := le_top
  let r : (bar X L).X ⟶ T.X := D.map h
  let v : T.X ⟶ PSpace ι := u
  have hv : r ≫ v = f := hu
  have hfst : r ≫ b.hom = (cart X L).hom :=
    (Tower.natural_pb_fst hx.natural nb h).trans (Category.comp_id _)
  have hsnd : r ≫ T.π = (bar X L).π ≫ Sp.map E.val.toRingHom :=
    Tower.natural_pb_snd hx.natural nb h
  let emb (g : Gal(L/k)) : E →ₐ[k] L := g.toAlgHom.comp E.val
  have proj (g : Gal(L/k)) :
      (act X L g ≫ r) ≫ T.π = (bar X L).π ≫ Sp.map (emb g).toRingHom := by
    rw [Category.assoc, hsnd, ← Category.assoc, act_π, Category.assoc, ← Sp.map_comp]
    rfl
  have fac (g g' : Gal(L/k)) (e : emb g = emb g') : act X L g ≫ f = act X L g' ≫ f := by
    have eq : act X L g ≫ r = act X L g' ≫ r := by
      apply b.pb.hom_ext
      · rw [Category.assoc, Category.assoc, hfst, act_cart, act_cart]
      · rw [proj, proj, e]
    rw [← hv, ← Category.assoc, eq, Category.assoc]
  exact ⟨E, inferInstance, fac⟩

/-- A function of Galois automorphisms depending only on their restriction
to a finite subextension takes finitely many values. -/
theorem finite_range_of_restriction {A : Type*} (F : Gal(L/k) → A)
    (E : IntermediateField k L) [FiniteDimensional k E]
    (fac : ∀ g g' : Gal(L/k), g.toAlgHom.comp E.val = g'.toAlgHom.comp E.val →
      F g = F g') : (Set.range F).Finite := by
  classical
  let emb (g : Gal(L/k)) : E →ₐ[k] L := g.toAlgHom.comp E.val
  refine (Set.finite_range fun z => F (Function.invFun emb z)).subset
    (Set.range_subset_iff.mpr fun g => ⟨emb g, ?_⟩)
  exact fac _ _ (Function.invFun_eq (f := emb) ⟨g, rfl⟩)

/-- A geometric projective-space-valued morphism has finitely many conjugates. -/
theorem finite_projective_orbit [Algebra.IsAlgebraic k L] {ι : Type} [Finite ι]
    (f : (bar X L).X ⟶ PSpace ι) :
    (Set.range fun g : Gal(L/k) => act X L g ≫ f).Finite := by
  obtain ⟨E, _, fac⟩ := exists_projective_factor X L f
  exact finite_range_of_restriction L _ E fac

/-- A finite orbit factors through a finite quotient. A set-theoretic
section of the quotient suffices for both translation identities. -/
theorem exists_orbit_quotient {Y : Scheme.{0}} (f : (bar X L).X ⟶ Y)
    (hf : (Set.range fun g : Gal(L/k) => act X L g ≫ f).Finite) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P) (q : Gal(L/k) →* P) (lift : P → Gal(L/k)),
      Function.RightInverse lift q ∧
      (∀ g t, act X L g ≫ act X L (lift t) ≫ f = act X L (lift (q g * t)) ≫ f) ∧
      (∀ t g, act X L (lift t) ≫ act X L g ≫ f = act X L (lift (t * q g)) ≫ f) := by
  classical
  let O := Set.range fun g : Gal(L/k) => act X L g ≫ f
  let tr (g : Gal(L/k)) (x : O) : O :=
    ⟨act X L g ≫ x.val, by
      obtain ⟨h, he⟩ := x.property
      refine ⟨g * h, ?_⟩
      dsimp only at he ⊢
      rw [act_mul, Category.assoc, he]⟩
  have tr_one (x : O) : tr 1 x = x := by
    apply Subtype.ext
    change act X L 1 ≫ x.val = x.val
    rw [act_one, Category.id_comp]
  have tr_mul (g h : Gal(L/k)) (x : O) : tr (g * h) x = tr g (tr h x) := by
    apply Subtype.ext
    change act X L (g * h) ≫ x.val = act X L g ≫ act X L h ≫ x.val
    rw [act_mul, Category.assoc]
  let p : Gal(L/k) →* Equiv.Perm O := {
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
  have fac (g h : Gal(L/k)) (e : q g = q h) : act X L g ≫ f = act X L h ≫ f := by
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

end Tate.FieldBase

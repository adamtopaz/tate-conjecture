module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIFiber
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
open OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Fiber

namespace Tate

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K)

open CategoryTheory.Limits Spread in
/-- A projective-space-valued morphism of the geometric fiber descends to
a finite extension. Its conjugate depends only on the restriction of the
Galois automorphism to that extension. -/
theorem finite_projective_orbit {ι : Type} [Finite ι] (f : (bar X).X ⟶ PSpace ι) :
    (Set.range fun g : GK K => act X g ≫ f).Finite := by
  classical
  let : Algebra K qbar := (inclQbar K).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let I := WithTop (Finset qbar)
  let S := (RingTower.alg K qbar).spec
  have nb : S.Natural (.const _ (Sp K)) (algBase K qbar) := by
    intro i j h
    change S.map h ≫ algBase K qbar i = algBase K qbar j ≫ 𝟙 _
    rw [Category.comp_id]
    exact algBase_natural K qbar h
  have hx := Tower.cartesian_const (I := I) X.π
  let D := Tower.pb hx.natural nb
  have : D.Good := (hx.pb_snd nb).good_of_qcqs
    (fun _ => inferInstance) (fun _ => inferInstance)
  have := isFP_PSpace ι
  obtain ⟨i, hi, he⟩ := eventually_stages.mp <| D.descends_map
    (WithTop.coe_ne_top (a := (∅ : Finset qbar))) (terminal.from (PSpace ι))
    (terminal.from _) f (Subsingleton.elim ..)
  obtain ⟨_, u, hu, -⟩ := he i le_rfl
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  let E := IntermediateField.adjoin K (s : Set qbar)
  have : FiniteDimensional K E := RingTower.finite_alg K qbar s
  let T := X.baseChange (Sp.map (algebraMap K E))
  let b := X.cart (Sp.map (algebraMap K E))
  let h : (↑s : I) ≤ ⊤ := le_top
  let r : (bar X).X ⟶ T.X := D.map h
  let v : T.X ⟶ PSpace ι := u
  have hv : r ≫ v = f := hu
  have hfst : r ≫ b.hom = (cart X).hom :=
    (Tower.natural_pb_fst hx.natural nb h).trans (Category.comp_id _)
  have hsnd : r ≫ T.π = (bar X).π ≫ Sp.map E.val.toRingHom :=
    Tower.natural_pb_snd hx.natural nb h
  let emb (g : GK K) : E →ₐ[K] qbar :=
    { g.val.toRingHom.comp E.val.toRingHom with commutes' := apply_inclQbar K g }
  have proj (g : GK K) :
      (act X g ≫ r) ≫ T.π = (bar X).π ≫ Sp.map (emb g).toRingHom := by
    rw [Category.assoc, hsnd, ← Category.assoc, act_π, Category.assoc, ← Sp.map_comp]
  have fac (g g' : GK K) (e : emb g = emb g') : act X g ≫ f = act X g' ≫ f := by
    have eq : act X g ≫ r = act X g' ≫ r := by
      apply b.pb.hom_ext
      · rw [Category.assoc, Category.assoc, hfst, act_cart, act_cart]
      · rw [proj, proj, e]
    rw [← hv, ← Category.assoc, eq, Category.assoc]
  refine (Set.finite_range fun z => act X (Function.invFun emb z) ≫ f).subset
    (Set.range_subset_iff.mpr fun g => ⟨emb g, ?_⟩)
  exact fac _ _ (Function.invFun_eq ⟨g, rfl⟩)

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

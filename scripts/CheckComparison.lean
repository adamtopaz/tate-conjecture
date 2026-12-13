module

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Tate.Geometry
import Tate.Specialization
import Tate.FieldAction
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Along
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Number

/-!
# Scope of the upstream specialization result

Apply the same comparison proof as the divisor argument to an arbitrary
smooth projective scheme and degree. See docs/comparison.md for the
source declarations. This separate check adds no imports to the Tate proofs.
-/

noncomputable section
namespace CheckComparison

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Arith.Local Cell Groups MumfordTate MumfordTate.Spec
open Tate.FieldBase

local instance : ArtinKit := Tate.Inputs.artin
local instance : ArchTateTheory := Tate.Inputs.archTate
local instance : Frames.Existence := Tate.Inputs.specialization.frames

variable {k : Type} [Field k]

/-- Comparison in a rational Betti frame and its image under Artin comparison.
The left group is the smallest algebraic subgroup defined over ℚ containing
the Hodge torus action.
The right group uses the full geometric-fiber Galois action by pullback.
Both groups are compared inside the complex general linear group.
`Comparison s False` requires inclusion. `Comparison s True` adds equality. -/
def Comparison (s : k →+* ℂ) (equality : Prop) : Prop :=
  ∀ (X : SchFT k), Smooth X.π → IsProjective X.π → ∀ i : ℤ,
    (∃ m : ℕ, Nonempty ((single X).Frames s i (Fin m))) ∧
    ∀ {n : Type} [DecidableEq n] [Fintype n] (r : (single X).Frames s i n)
      (L : Type) [Field L] [Algebra k L] [IsAlgClosure k L],
    (∃ t : L →+* ℂ, t.comp (algebraMap k L) = s) ∧
    ∀ (t : L →+* ℂ) (ht : t.comp (algebraMap k L) = s) (ℓ : Nat.Primes),
    ∃ b : Module.Basis n ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ i),
      (∀ j, b j = singleETX (SFT.forget _) ℓ i (bar X L)
        ((Along.singleCart (cart X L)).etLift ℓ i (Geo.hol_pt_comp ht) (r.b j))) ∧
    ∃ ρ : Gal(L/k) →* GL n ℚ_[ℓ], Continuous ρ ∧
      (∀ τ, (ρ τ).val = LinearMap.toMatrix b b (Et.pullQ ℓ i (act X L τ))) ∧
      let H := zSubgroupClosureOver ℚ (Set.range r.mhs.action)
      let G := zIdentityComponent (zSubgroupClosure
        (Set.range fun τ => GeneralLinearGroup.map (stdEmb ℓ) (ρ τ)))
      H ≤ G ∧ (equality → H = G)

variable [CharZero k] [Algebra.EssFiniteType ℚ k]

attribute [local implicit_reducible] SFT.forget

private theorem compareAt (s : k →+* ℂ) (eq : Prop)
    (heq : eq → AllCompared s) : Comparison s eq := by
  let a := Tate.Inputs.specialization.assertions k
  intro X hs hp i
  refine ⟨Frames.Existence.fin _ _ _, ?_⟩
  intro n _ _ r L _ _ _
  refine ⟨(a.restriction s L).1, ?_⟩
  intro t ht ℓ
  have g : Generated s r.lens := .of ⟨X, hs, hp, i, r, rfl⟩
  have v := a.valid s _ g
  obtain ⟨ρ, hr, hc⟩ := v.reads ℓ L t ht
  obtain ⟨res, hsur, he⟩ := (a.restriction s L).2 t ht
  obtain ⟨c, hb, hmat⟩ :=
    a.exactAt r ℓ L t ht hr (single (bar X L)) (Along.singleCart (cart X L))
      (Along.isCart_singleCart (cart X L)) (Geo.hol_pt_comp ht)
  let u := singleETX (SFT.forget _) ℓ i (bar X L)
  refine ⟨c.map u, ?_, ρ, hc, ?_, ?_⟩
  · intro j
    rw [Module.Basis.map_apply, hb]
  · intro τ
    rw [hmat]
    ext j m
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_apply]
    unfold u
    rw [← singleETX_galois, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  · have hrange : Set.range (fun σ => r.lens.T (.et ℓ σ)) =
        Set.range (fun τ => GeneralLinearGroup.map (stdEmb ℓ) (ρ τ)) := by
      rw [← hsur.range_comp (fun τ => GeneralLinearGroup.map (stdEmb ℓ) (ρ τ))]
      exact congrArg Set.range (funext fun σ => hr σ _ (he σ))
    change r.mhs.mt ≤ _ ∧ (eq → r.mhs.mt = _)
    rw [← (lens_hasMHS r).mt_eq, ← hrange]
    exact ⟨v.contained ℓ, fun h => heq h _ g ℓ⟩

theorem atEveryEmbedding (s : k →+* ℂ) : Comparison s False :=
  compareAt s False False.elim

theorem atVeryGeneralEmbeddings :
    VeryGeneral (fun s : k →+* ℂ => Comparison s True) := by
  intro r x hx
  obtain ⟨E, hc, h0, h⟩ := (Tate.Inputs.specialization.assertions k).compared r x hx
  exact ⟨E, hc, h0, fun s hs => compareAt s True (fun _ => h s hs)⟩

/-- Over a number field all embeddings have the same empty tuple of
transcendence-basis coordinates. Thus the very general statement holds everywhere. -/
theorem overNumberFields {K : Type} [Field K] [NumberField K] (s : K →+* ℂ) :
    Comparison s True := by
  let a := (Tate.Inputs.specialization.assertions K).manyEmbeddings
  obtain ⟨r, x, hx⟩ := a.tbasis
  obtain ⟨E, hc, h0, h⟩ := atVeryGeneralEmbeddings r x hx
  obtain ⟨t, ht⟩ := a.exists_embedding r x hx E hc h0
  have e : s ∘ x = t ∘ x := by
    funext j
    exact (hx.1.transcendental j (Algebra.IsAlgebraic.isAlgebraic (x j))).elim
  exact h s (e.symm ▸ ht)

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``atEveryEmbedding, ``atVeryGeneralEmbeddings, ``overNumberFields] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

end CheckComparison

module

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
public import Tate.Fixed

/-!
# Invariants before scalar extension

A client check of the rational and integral Tate isomorphisms. We take
invariants in the geometric Néron–Severi group over ℤ before tensoring.
There is no assumption that a fixed geometric class descends integrally.

The only finiteness used in the base change argument is finite generation
of the abelian group M. Its endomorphisms form a Noetherian ℤ-module.
-/

@[expose] public section
noncomputable section
namespace CheckInvariants

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Arith.Local PeriodRelations.Picard Tate.FieldBase
open scoped TensorProduct

section BaseChange
variable {M G : Type} [AddCommGroup M] [Group G] (ρ : Representation ℤ G M)
  (R : Type) [CommRing R]

abbrev extended : Representation R G (R ⊗[ℤ] M) :=
  (Module.End.baseChangeHom ℤ R M).toMonoidHom'.comp ρ

/-- A finite family of the differences ρ(g) − 1 tests the whole fixed submodule
if the family spans all such differences over ℤ. -/
private theorem difference_exact (F : Finset (Module.End ℤ M))
    (hF : (F : Set (Module.End ℤ M)) ⊆ Set.range fun g => ρ g - 1)
    (hspan : Submodule.span ℤ (Set.range fun g => ρ g - 1) =
      Submodule.span ℤ (F : Set (Module.End ℤ M))) :
    Function.Exact ρ.invariants.subtype (LinearMap.pi fun f : F => f.val) := by
  rw [LinearMap.exact_iff, Submodule.range_subtype]
  ext x
  rw [LinearMap.mem_ker, Representation.mem_invariants]
  constructor
  · intro hx g
    have hg : ρ g - 1 ∈ Submodule.span ℤ (F : Set (Module.End ℤ M)) := by
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self g)
    suffices h : (ρ g - 1) x = 0 from sub_eq_zero.mp h
    refine Submodule.span_induction (p := fun f _ => f x = 0) ?_ rfl ?_ ?_ hg
    · intro f hf
      exact congrFun hx ⟨f, hf⟩
    · intro a b _ _ ha hb
      simp only [LinearMap.add_apply, ha, hb, add_zero]
    · intro a f _ h
      simp only [LinearMap.smul_apply, h, smul_zero]
  · intro hx
    funext f
    change f.val x = 0
    obtain ⟨g, hg⟩ := hF f.property
    rw [← hg, LinearMap.sub_apply, hx, Module.End.one_apply, sub_self]

/-- A finite product can be moved across the tensor product. -/
private theorem evaluate_difference (F : Finset (Module.End ℤ M))
    [DecidableEq F] (v : R ⊗[ℤ] M) (f : F) :
    TensorProduct.piRight ℤ R R (fun _ : F => M)
      (((LinearMap.pi fun j : F => j.val).lTensor R) v) f = f.val.baseChange R v := by
  induction v using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]

variable [Module.Finite ℤ M] [Module.Flat ℤ R]

/-- Any fixed element after flat base change comes from the integral fixed part.
Using all group elements as coordinates at once would require a possibly infinite product. -/
theorem range_baseChange :
    LinearMap.range (ρ.invariants.subtype.baseChange R) = (extended ρ R).invariants := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [Representation.mem_invariants]
    intro g
    change (ρ g).baseChange R _ = _
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact congrArg (fun m => a ⊗ₜ[ℤ] m) (x.property g)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro v hv
    obtain ⟨F, hF, hs⟩ :=
      (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) (Set.range fun g => ρ g - 1)).mp
        (IsNoetherian.noetherian _)
    have hex := Module.Flat.lTensor_exact R (difference_exact ρ F hF hs)
    change v ∈ Set.range (ρ.invariants.subtype.lTensor R)
    apply (hex v).mp
    apply (TensorProduct.piRight ℤ R R (fun _ : F => M)).injective
    rw [map_zero]
    funext f
    rw [evaluate_difference, Pi.zero_apply]
    obtain ⟨g, hg⟩ := hF f.property
    rw [← hg, LinearMap.baseChange_sub, LinearMap.baseChange_one,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact hv g

def invariantsBaseChange :
    R ⊗[ℤ] ρ.invariants ≃ₗ[R] (extended ρ R).invariants :=
  (LinearEquiv.ofInjective (ρ.invariants.subtype.baseChange R)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := R) _
      ρ.invariants.subtype_injective)).trans
    (LinearEquiv.ofEq _ _ (range_baseChange ρ R))

theorem invariantsBaseChange_tmul (a : R) (x : ρ.invariants) :
    (invariantsBaseChange ρ R (a ⊗ₜ[ℤ] x)).val = a ⊗ₜ[ℤ] (x.val : M) := rfl

end BaseChange

local instance : ArtinKit := Tate.Inputs.artin
local instance : Kernels := Tate.Inputs.kernels
local instance : ChernLaws := Tate.Inputs.chern

/-- The geometric NS group embeds in finitely generated integral Betti cohomology. -/
theorem finiteNS {L : Type} [Field L] [IsAlgClosed L] (Y : SchFT L)
    [Smooth Y.π] [IsProjective Y.π] (t : L →+* ℂ) : Module.Finite ℤ (NS Y) := by
  let e := Cell.singleB (Sp.pt t) ℤ 2 Y
  exact Module.Finite.of_injective (e.symm.toLinearMap.comp
    ((cQHom Y (Sp.pt t)).toIntLinearMap.comp (nsEquiv Y (Sp.pt t)).toIntLinearEquiv.toLinearMap))
    (e.symm.injective.comp ((cQ_injective Y (Sp.pt t)).comp (nsEquiv Y (Sp.pt t)).injective))

variable {k : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℚ k]
  (X : SchFT k) (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]
  (t : L →+* ℂ) (ℓ : Nat.Primes) [Smooth X.π] [IsProjective X.π]

theorem finiteGeometricNS : Module.Finite ℤ (NS (bar X L)) := by
  have : Smooth (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  exact finiteNS _ (Classical.choice (exists_complex_embedding (k := k) L))

/-- Rational Tate with the invariant subgroup taken over ℤ. -/
def rational :
    ℚ_[ℓ] ⊗[ℤ] (galoisNS X L).invariants ≃ₗ[ℚ_[ℓ]] Representation.invariants (rhoTw X L ℓ) := by
  letI := finiteGeometricNS X L
  exact (invariantsBaseChange (galoisNS X L) ℚ_[ℓ]).trans (fixedQ X L t ℓ)

/-- Integral Tate in the same order, including ℓ-primary torsion. -/
def integral :
    ℤ_[ℓ] ⊗[ℤ] (galoisNS X L).invariants ≃ₗ[ℤ_[ℓ]] Representation.invariants (rhoTwZ X L ℓ) := by
  letI := finiteGeometricNS X L
  exact (invariantsBaseChange (galoisNS X L) ℤ_[ℓ]).trans (fixedZ X L t ℓ)

theorem rational_tmul (a : ℚ_[ℓ]) (x : (galoisNS X L).invariants) :
    (rational X L t ℓ (a ⊗ₜ[ℤ] x)).val = cycleQ X L t ℓ (a ⊗ₜ[ℤ] x.val) := rfl

theorem integral_tmul (a : ℤ_[ℓ]) (x : (galoisNS X L).invariants) :
    (integral X L t ℓ (a ⊗ₜ[ℤ] x)).val = cycleZ X L t ℓ (a ⊗ₜ[ℤ] x.val) := rfl

theorem rational_clNS (a : ℚ_[ℓ]) (M : (bar X L).X.Line)
    (h : clNS (bar X L) M ∈ (galoisNS X L).invariants) :
    (rational X L t ℓ (a ⊗ₜ[ℤ] ⟨clNS (bar X L) M, h⟩)).val = a • c1Q (bar X L) t ℓ M :=
  (rational_tmul X L t ℓ a _).trans (cycleQ_clNS X L t ℓ a M)

theorem integral_clNS (a : ℤ_[ℓ]) (M : (bar X L).X.Line)
    (h : clNS (bar X L) M ∈ (galoisNS X L).invariants) :
    (integral X L t ℓ (a ⊗ₜ[ℤ] ⟨clNS (bar X L) M, h⟩)).val = a • c1Z (bar X L) t ℓ M :=
  (integral_tmul X L t ℓ a _).trans (cycleZ_clNS X L t ℓ a M)

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``range_baseChange, ``invariantsBaseChange, ``invariantsBaseChange_tmul,
      ``finiteNS, ``finiteGeometricNS, ``rational, ``integral, ``rational_tmul, ``integral_tmul,
      ``rational_clNS, ``integral_clNS] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

end CheckInvariants

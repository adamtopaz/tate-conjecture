module

public import Tate.FieldAction
public import Tate.Averaging
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Tate.FieldNorm
import Tate.FieldOrbits

/-!
# Descent of divisor classes over characteristic-zero fields

Let L be an algebraic closure of k with a chosen embedding into ℂ.
For each projective map, the product of its conjugate line bundles descends
to k. Its integral first Chern class is the sum of those of the conjugates,
with all multiplicities from the finite quotient retained. We divide by
the order of the quotient only after extending coefficients to ℚℓ.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]

/-- Finite-orbit vectors form a submodule even without semisimplicity. -/
def potential (ℓ : Nat.Primes) : Submodule ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ 2) where
  carrier := {v | (Set.range fun g => rhoTw X L ℓ g v).Finite}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    refine ((hv.prod hw).image fun z => z.1 + z.2).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨(rhoTw X L ℓ g v, rhoTw X L ℓ g w), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩,
      (map_add (rhoTw X L ℓ g) v w).symm⟩
  smul_mem' a v hv := by
    refine (hv.image (a • ·)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨rhoTw X L ℓ g v, ⟨g, rfl⟩, (map_smul (rhoTw X L ℓ g) a v).symm⟩

variable [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)

/-- The span of Chern classes of line bundles over L. -/
def divisorSpan : Submodule ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ 2) :=
  Submodule.span ℚ_[ℓ] (Set.range (c1Q (bar X L) t ℓ))

/-- The span of Chern classes of line bundles pulled back from X. -/
def groundSpan : Submodule ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ 2) :=
  Submodule.span ℚ_[ℓ] (Set.range fun M : X.X.Line =>
    c1Q (bar X L) t ℓ ((cart X L).hom.lineMap M))

theorem groundSpan_le : groundSpan X L t ℓ ≤ divisorSpan X L t ℓ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, rfl⟩
  exact Submodule.subset_span ⟨_, rfl⟩

theorem groundSpan_fixed (v) (hv : v ∈ groundSpan X L t ℓ) :
    Averaging.Fixed (rhoTw X L ℓ) v := by
  intro g
  change rhoTw X L ℓ g v = v
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M, rfl⟩ := h
    exact rhoTw_ground X L t ℓ g M
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

section Products

variable {L}

theorem c1Z_prod (Y : SchFT L) {P : Type*} [Fintype P] (M : P → Y.X.Line) :
    c1Z Y t ℓ (∏ i, M i) = ∑ i, c1Z Y t ℓ (M i) := by
  classical
  generalize (Finset.univ : Finset P) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    have h := c1Z_mul Y t ℓ 1 1
    rw [one_mul] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, c1Z_mul, ih]

theorem c1Q_prod (Y : SchFT L) {P : Type*} [Fintype P] (M : P → Y.X.Line) :
    c1Q Y t ℓ (∏ i, M i) = ∑ i, c1Q Y t ℓ (M i) := by
  unfold c1Q
  rw [c1Z_prod, map_sum]

end Products

/-- The sum of integral classes of a permuted projective family comes
from a single line bundle over k. -/
theorem exists_norm_c1Z {ι : Type} [Fintype ι] {P : Type*} [Group P] [Fintype P]
    (q : Gal(L/k) →* P) (fam : P → ((bar X L).X ⟶ PSpace ι))
    (hf : ∀ g i, act X L g ≫ fam i = fam (q g * i)) :
    ∃ M : X.X.Line, c1Z (bar X L) t ℓ ((cart X L).hom.lineMap M) =
      ∑ i, c1Z (bar X L) t ℓ ((fam i).lineMap (PSpace.O1 ι)) := by
  let := (t.comp (algebraMap k L)).charZero
  obtain ⟨M, hM⟩ := exists_norm_line X L q fam hf
  exact ⟨M, (c1Z_eq _ t ℓ hM).trans (c1Z_prod t ℓ _ _)⟩

private def projectiveClass {ι : Type} (f : (bar X L).X ⟶ PSpace ι) :=
  c1Q (bar X L) t ℓ (f.lineMap (PSpace.O1 ι))

private theorem rhoTw_projectiveClass {ι : Type} (f : (bar X L).X ⟶ PSpace ι) (g : Gal(L/k)) :
    rhoTw X L ℓ g (projectiveClass X L t ℓ f) = projectiveClass X L t ℓ (act X L g ≫ f) := by
  rw [projectiveClass, projectiveClass, rhoTw_c1Q, Scheme.Hom.comp_lineMap]
  rfl

private theorem projectiveClass_good [Algebra.IsAlgebraic k L]
    {ι : Type} [Finite ι] (f : (bar X L).X ⟶ PSpace ι) :
    Averaging.Good (rhoTw X L ℓ) (groundSpan X L t ℓ) (projectiveClass X L t ℓ f) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨P, _, _, q, lift, _, left, right⟩ :=
    exists_orbit_quotient X L f (finite_projective_orbit X L f)
  let fam := fun i => act X L (lift i) ≫ f
  obtain ⟨M, hM⟩ := exists_norm_c1Z X L t ℓ q fam left
  refine Averaging.good_of_mulRight lift q (fun i => projectiveClass X L t ℓ (fam i)) ?_ ?_
  · intro g i
    rw [rhoTw_projectiveClass, rhoTw_projectiveClass, right]
  · refine Submodule.subset_span ⟨M, ?_⟩
    have eq := congrArg (Et.tower (bar X L).X ℓ 2).toRat hM
    rw [map_sum] at eq
    exact eq

variable [IsQuasiProjective (bar X L).π]

/-- Every line bundle becomes very ample upon tensoring by a sufficiently
large power of an ample bundle. Subtract the class of that power. -/
private theorem divisorSpan_le_of_projective
    (U : Submodule ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ 2))
    (h : ∀ (ι : Type) [Finite ι] (f : (bar X L).X ⟶ PSpace ι), projectiveClass X L t ℓ f ∈ U) :
    divisorSpan X L t ℓ ≤ U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨N, rfl⟩
  change c1Q (bar X L) t ℓ N ∈ U
  have very {M : (bar X L).X.Line} (hM : M.IsVeryAmple (bar X L).π) :
      c1Q (bar X L) t ℓ M ∈ U := by
    obtain ⟨_, _, f, _, e⟩ := hM
    rw [← c1Q_eq _ _ _ e]
    exact h _ f
  obtain ⟨H, hH⟩ := IsQuasiProjective.exists_isAmple (bar X L).π
  obtain ⟨n, h₁, h₂⟩ := ((hH.eventually_isVeryAmple_mul N (bar X L).π).and
    (hH.eventually_isVeryAmple (bar X L).π)).exists
  simpa only [c1Q_mul, add_sub_cancel_left] using U.sub_mem (very h₁) (very h₂)

variable [Algebra.IsAlgebraic k L]

/-- A geometric divisor class descends rationally exactly when Galois fixes it. -/
theorem ground_iff (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ groundSpan X L t ℓ ↔
      v ∈ divisorSpan X L t ℓ ∧ ∀ g : Gal(L/k), rhoTw X L ℓ g v = v :=
  Averaging.mem_iff_of_le_good (groundSpan_fixed X L t ℓ) (groundSpan_le X L t ℓ)
    (divisorSpan_le_of_projective X L t ℓ _ fun _ _ f => projectiveClass_good X L t ℓ f)

/-- Every geometric divisor class has finite Galois orbit. -/
theorem divisorSpan_le_potential : divisorSpan X L t ℓ ≤ potential X L ℓ := by
  refine divisorSpan_le_of_projective X L t ℓ _ fun ι _ f => ?_
  refine ((finite_projective_orbit X L f).image (projectiveClass X L t ℓ)).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, (rhoTw_projectiveClass X L t ℓ f g).symm⟩

/-- The geometric Tate inclusion implies the ground-field assertion. -/
theorem arithmetic_of_potential (h : potential X L ℓ ≤ divisorSpan X L t ℓ)
    (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ groundSpan X L t ℓ ↔ ∀ g : Gal(L/k), rhoTw X L ℓ g v = v := by
  rw [ground_iff]
  refine ⟨And.right, fun hv => ⟨h ?_, hv⟩⟩
  change (Set.range fun g => rhoTw X L ℓ g v).Finite
  simp only [hv]
  exact Set.finite_range_const

end Tate.FieldBase

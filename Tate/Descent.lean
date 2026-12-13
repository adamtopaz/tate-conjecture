module

public import Tate.Chern
public import Tate.Twist
public import Tate.Averaging
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Tate.Norm
import Tate.Orbits

/-!
# Arithmetic descent of the span of divisor classes

For a quasi-projective geometric fiber, the invariant vectors in the
geometric divisor span are exactly the span of ground-field divisors.
We descend products of conjugate very ample line bundles and divide
by the number of factors in the coefficient field. In particular, no
vanishing of the ground-field Brauer group enters this argument.
-/

@[expose] public section
noncomputable section

namespace Tate

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local MumfordTate.H.CI Fiber

variable {K : IntermediateField ℚ ℂ} [NumberField K] (X : SchFT K) (ℓ : Nat.Primes)

/-- The span of geometric Kummer classes. -/
def divisorSpan : Submodule ℚ_[ℓ] (Et.cohomQ (bar X).X ℓ 2) :=
  Submodule.span ℚ_[ℓ] (Set.range (c1Q (bar X) ℓ))

/-- The span of Kummer classes of bundles pulled back from the ground field. -/
def groundSpan : Submodule ℚ_[ℓ] (Et.cohomQ (bar X).X ℓ 2) :=
  Submodule.span ℚ_[ℓ] (Set.range fun L : X.X.Line =>
    c1Q (bar X) ℓ ((cart X).hom.lineMap L))

theorem groundSpan_le : groundSpan X ℓ ≤ divisorSpan X ℓ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, rfl⟩
  exact Submodule.subset_span ⟨_, rfl⟩

theorem rhoTw_c1Q (g : GK K) (L : (bar X).X.Line) :
    rhoTw X ℓ g (c1Q (bar X) ℓ L) = c1Q (bar X) ℓ ((act X g).lineMap L) :=
  (rhoTw_apply X ℓ g _).trans (c1Q_pull (bar X) ℓ (Y := bar X) _ _ (act_π X g) L)

theorem groundSpan_fixed (v) (hv : v ∈ groundSpan X ℓ) : Averaging.Fixed (rhoTw X ℓ) v := by
  intro g
  change rhoTw X ℓ g v = v
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨L, rfl⟩ := h
    rw [rhoTw_c1Q, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, act_cart]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

theorem c1Q_prod (Y : SchFT qbar) {P : Type*} [Fintype P] (L : P → Y.X.Line) :
    c1Q Y ℓ (∏ t, L t) = ∑ t, c1Q Y ℓ (L t) := by
  classical
  generalize (Finset.univ : Finset P) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    have h := c1Q_mul Y ℓ 1 1
    rw [one_mul] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  | @insert t s ht ih => rw [Finset.prod_insert ht, Finset.sum_insert ht, c1Q_mul, ih]

private def projectiveClass {ι : Type} (f : (bar X).X ⟶ PSpace ι) :=
  c1Q (bar X) ℓ (f.lineMap (PSpace.O1 ι))

private theorem rhoTw_projectiveClass {ι : Type} (f : (bar X).X ⟶ PSpace ι) (g : GK K) :
    rhoTw X ℓ g (projectiveClass X ℓ f) = projectiveClass X ℓ (act X g ≫ f) := by
  rw [projectiveClass, projectiveClass, rhoTw_c1Q, Scheme.Hom.comp_lineMap]
  rfl

private theorem projectiveClass_good {ι : Type} [Finite ι] (f : (bar X).X ⟶ PSpace ι) :
    Averaging.Good (rhoTw X ℓ) (groundSpan X ℓ) (projectiveClass X ℓ f) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨P, _, _, q, lift, _, left, right⟩ :=
    exists_orbit_quotient X f (finite_projective_orbit X f)
  let fam := fun t => act X (lift t) ≫ f
  obtain ⟨L, hL⟩ := exists_norm_line X q fam left
  refine Averaging.good_of_mulRight lift q (fun t => projectiveClass X ℓ (fam t)) ?_ ?_
  · intro g t
    rw [rhoTw_projectiveClass, rhoTw_projectiveClass, right]
  · have eq := c1Q_eq (bar X) ℓ hL
    rw [c1Q_prod] at eq
    exact Submodule.subset_span ⟨L, eq⟩

variable [IsQuasiProjective (bar X).π]

private theorem divisorSpan_le_of_projective
    (U : Submodule ℚ_[ℓ] (Et.cohomQ (bar X).X ℓ 2))
    (h : ∀ (ι : Type) [Finite ι] (f : (bar X).X ⟶ PSpace ι), projectiveClass X ℓ f ∈ U) :
    divisorSpan X ℓ ≤ U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, rfl⟩
  change c1Q (bar X) ℓ L ∈ U
  have very {M : (bar X).X.Line} (hM : M.IsVeryAmple (bar X).π) : c1Q (bar X) ℓ M ∈ U := by
    obtain ⟨_, _, f, _, e⟩ := hM
    rw [← c1Q_eq _ _ e]
    exact h _ f
  obtain ⟨H, hH⟩ := IsQuasiProjective.exists_isAmple (bar X).π
  obtain ⟨n, h₁, h₂⟩ := ((hH.eventually_isVeryAmple_mul L (bar X).π).and
    (hH.eventually_isVeryAmple (bar X).π)).exists
  simpa only [c1Q_mul, add_sub_cancel_left] using U.sub_mem (very h₁) (very h₂)

/-- Arithmetic descent of divisor classes over any number field. -/
theorem ground_iff (v : Et.cohomQ (bar X).X ℓ 2) :
    v ∈ groundSpan X ℓ ↔ v ∈ divisorSpan X ℓ ∧ ∀ g : GK K, rhoTw X ℓ g v = v :=
  Averaging.mem_iff_of_le_good (groundSpan_fixed X ℓ) (groundSpan_le X ℓ)
    (divisorSpan_le_of_projective X ℓ _ fun _ _ f => projectiveClass_good X ℓ f)

/-- Finite-orbit vectors form a submodule even without semisimplicity. -/
def potential : Submodule ℚ_[ℓ] (Et.cohomQ (bar X).X ℓ 2) where
  carrier := {v | (Set.range fun g => rhoTw X ℓ g v).Finite}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    refine ((hv.prod hw).image fun z => z.1 + z.2).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨(rhoTw X ℓ g v, rhoTw X ℓ g w), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩,
      (map_add (rhoTw X ℓ g) v w).symm⟩
  smul_mem' a v hv := by
    refine (hv.image (a • ·)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨rhoTw X ℓ g v, ⟨g, rfl⟩, (map_smul (rhoTw X ℓ g) a v).symm⟩

/-- Every geometric divisor class has finite Galois orbit. -/
theorem divisorSpan_le_potential : divisorSpan X ℓ ≤ potential X ℓ := by
  refine divisorSpan_le_of_projective X ℓ _ fun ι _ f => ?_
  refine ((finite_projective_orbit X f).image (projectiveClass X ℓ)).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, (rhoTw_projectiveClass X ℓ f g).symm⟩

/-- The geometric Tate inclusion implies the ground-field assertion. -/
theorem arithmetic_of_potential (h : potential X ℓ ≤ divisorSpan X ℓ)
    (v : Et.cohomQ (bar X).X ℓ 2) :
    v ∈ groundSpan X ℓ ↔ ∀ g : GK K, rhoTw X ℓ g v = v := by
  rw [ground_iff]
  refine ⟨And.right, fun hv => ⟨h ?_, hv⟩⟩
  change (Set.range fun g => rhoTw X ℓ g v).Finite
  simp only [hv]
  exact Set.finite_range_const

end Tate

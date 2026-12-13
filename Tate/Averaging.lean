module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Abstract averaging

This is §5 of the descent notes. Let `r : G →* Module.End F V` be a linear action of a
monoid, and `W` a subspace that is pointwise fixed. A vector is `Good` if some
averaging operator sends its whole orbit into `W`. Averaging operators are closed
under composition, so good vectors form a submodule, and a good fixed vector lies in
`W`. The action need not factor through a finite quotient on all of `V`, and the good
vectors need not have a common field of definition.

A finite family of elements of `G` gives an averaging operator. A vector is good if the
sums of its orbit translates over the family lie in `W` (`good_of_sum`). This applies in
particular when the family is indexed by a finite group and translation by `g` permutes
the summands (`good_of_mulRight`).
-/

@[expose] public section

namespace Tate.Averaging

universe u v w x

variable {F : Type u} {G : Type v} {V : Type w} [Field F] [AddCommGroup V] [Module F V]
  [Monoid G] (r : G →* Module.End F V) (W : Submodule F V)

/-- `z` is fixed by every element of `G`. -/
def Fixed (z : V) : Prop :=
  ∀ g, r g z = z

/-- `A` is an averaging operator relative to `W`. It fixes every fixed vector, and
whenever `C` sends the orbit of `z` into `W`, `C` also sends `A z` into `W`. -/
def Avg (A : Module.End F V) : Prop :=
  (∀ z, Fixed r z → A z = z) ∧
    ∀ (C : Module.End F V) (z : V), (∀ g, C (r g z) ∈ W) → C (A z) ∈ W

/-- Some averaging operator relative to `W` sends the whole orbit of `v` into `W`. -/
def Good (v : V) : Prop :=
  ∃ A, Avg r W A ∧ ∀ g, A (r g v) ∈ W

variable {r W}

theorem avg_one : Avg r W 1 :=
  ⟨fun _ _ => rfl, fun C z h => by simpa using h 1⟩

/-- Averaging operators are closed under composition. -/
theorem Avg.mul {A B : Module.End F V} (hA : Avg r W A) (hB : Avg r W B) :
    Avg r W (B * A) := by
  refine ⟨fun z hz => by rw [Module.End.mul_apply, hA.1 z hz, hB.1 z hz], fun C z h => ?_⟩
  refine hB.2 C (A z) fun g => ?_
  refine hA.2 (C * r g) z fun t => ?_
  rw [Module.End.mul_apply, ← Module.End.mul_apply (r g), ← map_mul]
  exact h (g * t)

theorem good_zero : Good r W 0 :=
  ⟨1, avg_one, fun g => by simp⟩

theorem Good.smul {v : V} (hv : Good r W v) (c : F) : Good r W (c • v) := by
  obtain ⟨A, hA, h⟩ := hv
  exact ⟨A, hA, fun g => by rw [map_smul, map_smul]; exact W.smul_mem c (h g)⟩

theorem Good.add (hW : ∀ w ∈ W, Fixed r w) {x y : V} (hx : Good r W x) (hy : Good r W y) :
    Good r W (x + y) := by
  obtain ⟨A, hA, ha⟩ := hx
  obtain ⟨B, hB, hb⟩ := hy
  refine ⟨B * A, hA.mul hB, fun g => ?_⟩
  simp only [map_add, Module.End.mul_apply]
  rw [hB.1 _ (hW _ (ha g))]
  refine W.add_mem (ha g) (hA.2 B (r g y) fun t => ?_)
  rw [← Module.End.mul_apply (r t), ← map_mul]
  exact hb (t * g)

/-- If `W` is pointwise fixed, the good vectors form a submodule. -/
def good (hW : ∀ w ∈ W, Fixed r w) : Submodule F V where
  carrier := {v | Good r W v}
  add_mem' := Good.add hW
  zero_mem' := good_zero
  smul_mem' c _ hv := hv.smul c

@[simp]
theorem mem_good (hW : ∀ w ∈ W, Fixed r w) {v : V} : v ∈ good hW ↔ Good r W v :=
  Iff.rfl

theorem good_of_mem (hW : ∀ w ∈ W, Fixed r w) {w : V} (hw : w ∈ W) : Good r W w :=
  ⟨1, avg_one, fun g => by simpa [hW w hw g] using hw⟩

theorem le_good (hW : ∀ w ∈ W, Fixed r w) : W ≤ good hW :=
  fun _ hw => good_of_mem hW hw

/-- A good fixed vector lies in `W`. -/
theorem Good.mem_of_fixed {v : V} (hv : Good r W v) (hf : Fixed r v) : v ∈ W := by
  obtain ⟨A, hA, h⟩ := hv
  simpa [hA.1 v hf] using h 1

theorem span_le_good (hW : ∀ w ∈ W, Fixed r w) {s : Set V} (hs : ∀ x ∈ s, Good r W x) :
    Submodule.span F s ≤ good hW :=
  Submodule.span_le.mpr fun x hx => hs x hx

/-- A fixed vector in the span of good vectors lies in `W`. -/
theorem mem_of_mem_span (hW : ∀ w ∈ W, Fixed r w) {s : Set V} (hs : ∀ x ∈ s, Good r W x)
    {v : V} (hv : v ∈ Submodule.span F s) (hf : Fixed r v) : v ∈ W :=
  Good.mem_of_fixed (span_le_good hW hs hv) hf

/-- Abstract form of `ground_iff`: if `W ≤ S` and every vector of `S` is good, then `W`
is the subspace of fixed vectors in `S`. -/
theorem mem_iff_of_le_good (hW : ∀ w ∈ W, Fixed r w) {S : Submodule F V} (hWS : W ≤ S)
    (hS : S ≤ good hW) {v : V} : v ∈ W ↔ v ∈ S ∧ Fixed r v :=
  ⟨fun hv => ⟨hWS hv, hW v hv⟩, fun ⟨hv, hf⟩ => Good.mem_of_fixed (hS hv) hf⟩

/-! ## Finite families -/

section Finite

variable {ι : Type x} [Fintype ι]

variable (r) in
/-- The average of `r` over a finite nonempty family of elements of `G`. -/
def avgOver (h : ι → G) : Module.End F V :=
  (Fintype.card ι : F)⁻¹ • ∑ t, r (h t)

theorem avgOver_apply (h : ι → G) (z : V) :
    avgOver r h z = (Fintype.card ι : F)⁻¹ • ∑ t, r (h t) z := by
  rw [avgOver, LinearMap.smul_apply, LinearMap.sum_apply]

variable [CharZero F] [Nonempty ι]

theorem avg_avgOver (h : ι → G) : Avg r W (avgOver r h) := by
  refine ⟨fun z hz => ?_, fun C z hz => ?_⟩
  · have hz' : ∀ g, r g z = z := hz
    have hc : (Fintype.card ι : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [avgOver_apply]
    simp only [hz', Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rw [avgOver_apply, map_smul, map_sum]
    exact W.smul_mem _ (W.sum_mem fun t _ => hz (h t))

/-- Finite family criterion. If, for every `g`, the sum over the family of the
translates of `r g v` lies in `W`, then `v` is good. -/
theorem good_of_sum (h : ι → G) {v : V} (hv : ∀ g, ∑ t, r (h t) (r g v) ∈ W) :
    Good r W v :=
  ⟨avgOver r h, avg_avgOver h, fun g => by rw [avgOver_apply]; exact W.smul_mem _ (hv g)⟩

/-- Finite family criterion with permuted summands. -/
theorem good_of_equiv (h : ι → G) (u : ι → V) {v : V}
    (hu : ∀ g, ∃ e : ι ≃ ι, ∀ t, r (h t) (r g v) = u (e t)) (hs : ∑ t, u t ∈ W) :
    Good r W v :=
  good_of_sum h fun g => by
    obtain ⟨e, he⟩ := hu g
    rw [Finset.sum_congr rfl fun t _ => he t, e.sum_comp u]
    exact hs

end Finite

/-- Finite family criterion for a family indexed by a finite group `P`, where `g`
acts on the summands by right multiplication by `q g`. Here `q` need not be a
homomorphism, and `h` need not be a section of anything. -/
theorem good_of_mulRight [CharZero F] {P : Type x} [Group P] [Fintype P] (h : P → G)
    (q : G → P) (u : P → V) {v : V} (hu : ∀ g t, r (h t) (r g v) = u (t * q g))
    (hs : ∑ t, u t ∈ W) : Good r W v :=
  good_of_equiv h u (fun g => ⟨Equiv.mulRight (q g), hu g⟩) hs

end Tate.Averaging

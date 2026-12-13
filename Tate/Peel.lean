module

public import Tate.PureWeight
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish

/-!
# Passing from vertices to the cohomology of a cell

In degree j, a vertex in degree d contributes its cohomology in degree
j − d. A cut at a highest vertex gives an equivariant sequence exact in
the middle. Induction therefore excludes trivial subquotients as soon as
they are excluded at every vertex in the indicated degree.
-/

public section
noncomputable section

namespace Tate.FieldBase

open OAI.NumberTheory.Transcendence AlgebraicGeometry CategoryTheory
open Cell Groups MumfordTate MumfordTate.Spec

variable {k : Type} [Field k]

section Vertices

variable [HBFinite] {s : k →+* ℂ}

/-- Pullback intertwines two gauge actions scaled by the same scalar. -/
theorem pullB_smul_actB (g : Gauge s) (w : ℂ) {X Y : Cell (SchFT k)}
    (f : X ⟶ Y) (j : ℤ) (x : Y.HB (Sp.pt s) ℂ j) :
    pullB (Sp.pt s) ℂ j f ((w • g.actB Y j) x) =
      (w • g.actB X j) (pullB (Sp.pt s) ℂ j f x) := by
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, BaseGauge.actB_pull]

variable {ι : Type*} (g : ι → Gauge s) (w : ι → ℂ)

/-- Shift the cell and cohomological degree together. -/
theorem noInvariants_shift (X : Cell (SchFT k)) {d n j : ℤ} (hd : d + n = j)
    (h : NoInvariants (fun σ => w σ • (g σ).actB X n)) :
    NoInvariants (fun σ => w σ • (g σ).actB (X.shift d) j) := by
  let e := X.shiftB (Sp.pt s) ℂ hd
  refine NoInvariants.of_injective e.toLinearMap e.injective ?_ h
  intro σ x
  rw [LinearEquiv.coe_coe, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
  exact congrArg (w σ • ·) ((g σ).actB_shift hd x).symm

/-- Any family of gauges with a common scalar normalization on all
vertices can be tested one vertex at a time. -/
theorem noInvariants_of_vertices (X : Cell (SchFT k)) (j : ℤ)
    (h : ∀ i, NoInvariants (fun σ =>
      w σ • (g σ).actB (single (X.X i)) (j - X.deg i))) :
    NoInvariants (fun σ => w σ • (g σ).actB X j) := by
  induction X using peelInduction with
  | base X =>
    have : Subsingleton (X.HB (Sp.pt s) ℂ j) :=
      X.vanish (P := Betti.via (SFT.anFunctor (Sp.pt s)) ℂ) (fun i => isEmptyElim i)
    exact NoInvariants.of_subsingleton _
  | peel X i hi ih =>
    let c := X.peel i hi
    have hh : NoInvariants (fun σ => w σ • (g σ).actB c.high j) := by
      let e := X.peelVertexIso i hi
      refine NoInvariants.of_injective (pullB (Sp.pt s) ℂ j e.hom)
        (pullBIso (Sp.pt s) ℂ j e).injective ?_
        (noInvariants_shift g w (single (X.X i)) (d := X.deg i) (by omega) (h i))
      exact fun σ => pullB_smul_actB (g σ) (w σ) e.hom j
    exact NoInvariants.of_exact (pullB (Sp.pt s) ℂ j c.proj) (pullB (Sp.pt s) ℂ j c.incl)
      ((c.shortExact _).exact_mid j) (fun σ => pullB_smul_actB (g σ) (w σ) c.proj j)
      (fun σ => pullB_smul_actB (g σ) (w σ) c.incl j) hh (ih fun u => h u.val)

end Vertices

variable [CharZero k] [ArchTateTheory] [ArtinKit] [Geo.Mixed] [EtTate] [Frames.Existence]

/-- A smooth projective diagram has no trivial subquotient in degree j
with twist a if no vertex contributes weight zero. -/
theorem noInvariants_cell_of_ne (s : k →+* ℂ) (ℓ : Nat.Primes)
    (H : Subgroup (GalAt s)) [H.FiniteIndex] (X : Cell (SchFT k)) (j a : ℤ)
    (hs : ∀ i, Smooth (X.X i).π) (hp : ∀ i, IsProjective (X.X i).π)
    (hw : ∀ i, j - X.deg i ≠ 2 * a) (A : Assertions k) :
    NoInvariants (fun σ : H =>
      ((etGaugeAt s ℓ σ.val).chi⁻¹ ^ a) • (etGaugeAt s ℓ σ.val).actB X j) := by
  refine noInvariants_of_vertices (fun σ : H => etGaugeAt s ℓ σ.val)
    (fun σ => (etGaugeAt s ℓ σ.val).chi⁻¹ ^ a) X j ?_
  intro i
  have := hs i
  have := hp i
  exact noInvariants_projective s ℓ H _ _ a (hw i) A

/-- The negative-weight case used for a shifted punctured cube. -/
theorem noInvariants_cell (s : k →+* ℂ) (ℓ : Nat.Primes)
    (H : Subgroup (GalAt s)) [H.FiniteIndex] (X : Cell (SchFT k)) (j a : ℤ)
    (hs : ∀ i, Smooth (X.X i).π) (hp : ∀ i, IsProjective (X.X i).π)
    (hw : ∀ i, j - X.deg i < 2 * a) (A : Assertions k) :
    NoInvariants (fun σ : H =>
      ((etGaugeAt s ℓ σ.val).chi⁻¹ ^ a) • (etGaugeAt s ℓ σ.val).actB X j) :=
  noInvariants_cell_of_ne s ℓ H X j a hs hp (fun i => (hw i).ne) A

end Tate.FieldBase

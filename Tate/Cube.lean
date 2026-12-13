module

public import Tate.Peel
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedPair
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeOrigin

/-!
# The kernel of compactly supported to ambient cohomology

Resolve a normal crossings boundary by its closed intersection cube.
Deleting the origin leaves only terms of strictly negative weight in
degree 2a after twist a and the shift in the cone. The cone sequence
presents the kernel as a quotient of this shifted punctured cube.
Consequently any linear functional invariant on the kernel vanishes there.
-/

public section
noncomputable section

namespace Tate

section Kernel

variable {k ι U V W Z : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
  {ρ : ι → Module.End k V} {τ : ι → Module.End k W} {υ : ι → Module.End k U}

/-- The kernel is stable and has no trivial subquotients. -/
def NoInvariantsOnKer (υ : ι → Module.End k U) (r : U →ₗ[k] Z) : Prop :=
  ∃ hs : ∀ i, ∀ y ∈ LinearMap.ker r, υ i y ∈ LinearMap.ker r,
    NoInvariants (fun i => (υ i).restrict (hs i))

/-- If p, q are exact and q ∘ e = r with e an equivariant isomorphism,
the kernel of r is an equivariant quotient of the source of p. -/
theorem NoInvariants.on_kernel
    (h : NoInvariants ρ) (p : V →ₗ[k] W) (q : W →ₗ[k] Z)
    (e : U →ₗ[k] W) (r : U →ₗ[k] Z) (hpq : Function.Exact p q)
    (he : Function.Bijective e) (hr : ∀ y, q (e y) = r y)
    (hp : ∀ i x, p (ρ i x) = τ i (p x)) (hu : ∀ i y, e (υ i y) = τ i (e y)) :
    NoInvariantsOnKer υ r := by
  let E := LinearEquiv.ofBijective e he
  let f := E.symm.toLinearMap.comp p
  have ef (x) : e (f x) = p x := E.apply_symm_apply _
  have hf (i x) : f (ρ i x) = υ i (f x) := he.1 (by rw [ef, hp, hu, ef])
  have rf (x) : f x ∈ LinearMap.ker r := by
    rw [LinearMap.mem_ker, ← hr, ef, hpq.apply_apply_eq_zero]
  have lift (y) (hy : y ∈ LinearMap.ker r) : ∃ x, f x = y := by
    obtain ⟨x, hx⟩ := (hpq (e y)).mp ((hr y).trans hy)
    exact ⟨x, he.1 ((ef x).trans hx)⟩
  have hs (i) (y) (hy : y ∈ LinearMap.ker r) : υ i y ∈ LinearMap.ker r := by
    obtain ⟨x, rfl⟩ := lift y hy
    rw [← hf]
    exact rf _
  refine ⟨hs, NoInvariants.of_surjective (f.codRestrict _ rf) ?_
    (fun i x => Subtype.ext (hf i x)) h⟩
  intro y
  obtain ⟨x, hx⟩ := lift y.val y.prop
  exact ⟨x, Subtype.ext hx⟩

/-- Invariance restricted to the kernel suffices for vanishing there. -/
theorem NoInvariantsOnKer.vanish {r : U →ₗ[k] Z} (h : NoInvariantsOnKer υ r)
    (F : U →ₗ[k] k) (hF : ∀ i y, r y = 0 → F (υ i y) = F y)
    (y : U) (hy : r y = 0) : F y = 0 := by
  obtain ⟨_, ht⟩ := h
  have h0 := ht.functional_eq_zero (F.comp (LinearMap.ker r).subtype)
    (fun i x => hF i x.val x.prop)
  exact LinearMap.congr_fun h0 ⟨y, hy⟩

end Kernel

namespace FieldBase

open OAI.NumberTheory.Transcendence AlgebraicGeometry CategoryTheory
open Cell Groups MumfordTate MumfordTate.Spec

variable {k : Type} [Field k] [CharZero k] [ArchTateTheory] [ArtinKit] [Geo.Mixed]
  [EtTate] [Frames.Existence] (s : k →+* ℂ) (ℓ : Nat.Primes)
  (H : Subgroup (GalAt s)) [H.FiniteIndex]

section Cube

variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Cube ι ⥤ SchFT k}
  {D : ι → (X.obj Cube.empty).X.IdealSheafData}

/-- A vertex indexed by a nonempty set of cardinality m occurs in
degree m of the shifted punctured cube and contributes weight −m. -/
theorem noInvariants_punct (hX : Cube.IsClosedCube X D)
    (hs : (X.obj Cube.empty).π.SNC D) (hp : IsProjective (X.obj Cube.empty).π)
    (n a : ℤ) (hn : n = 2 * a) (A : Assertions k) :
    NoInvariants (fun σ : H => ((etGaugeAt s ℓ σ.val).chi⁻¹ ^ a) •
      (etGaugeAt s ℓ σ.val).actB ((Cube.punctCell X).shift 1) n) := by
  refine noInvariants_cell s ℓ H _ n a (fun i => hX.smooth hs i.val)
    (fun i => hX.projective hp i.val) ?_ A
  intro i
  change n - ((i.val.unop.card : ℤ) - 1 + 1) < 2 * a
  have := Finset.card_pos.mpr i.prop
  omega

variable [Cube.BettiPair]

local notation "bD" => SFT.closedImm (X.obj Cube.empty) (iInf D)

/-- The cube comparison identifies the maps to the ambient cohomology,
in addition to identifying the relative groups. Its kernel is therefore
a quotient of the shifted punctured cube. -/
theorem noInvariants_kernel_cube (hX : Cube.IsClosedCube X D)
    (hs : (X.obj Cube.empty).π.SNC D) (hp : IsProjective (X.obj Cube.empty).π)
    (n a : ℤ) (hn : n = 2 * a) (A : Assertions k) :
    NoInvariantsOnKer (fun σ : H =>
      ((etGaugeAt s ℓ σ.val).chi⁻¹ ^ a) • (etGaugeAt s ℓ σ.val).actB (pair bD) n)
      (pullB (Sp.pt s) ℂ n (inCone (singleMap bD))) := by
  let u := (Cube.augIso X).hom ≫ Cube.toPair X bD hX.factors
  have hu : Function.Bijective (pullB (Sp.pt s) ℂ n u) := by
    unfold u pullB
    rw [pullS_comp]
    exact (pullS_bijective_of_isIso _ _ _ _).comp (hX.qiso (Sp.pt s) ℂ n)
  have hcomp (z) : pullB (Sp.pt s) ℂ n (inCone (Cube.aug X)) (pullB (Sp.pt s) ℂ n u z) =
      pullB (Sp.pt s) ℂ n (inCone (singleMap bD)) z := by
    unfold u pullB
    rw [← pullS_comp_apply, ← Category.assoc, Cube.inCone_augIso, Cube.fromOrigin_toPair]
  exact (noInvariants_punct s ℓ H hX hs hp n a hn A).on_kernel
    (pullB (Sp.pt s) ℂ n (πCone (Cube.aug X))) (pullB (Sp.pt s) ℂ n (inCone (Cube.aug X)))
    (pullB (Sp.pt s) ℂ n u) (pullB (Sp.pt s) ℂ n (inCone (singleMap bD)))
    ((coneShortExact _ (Cube.aug X)).exact_mid n) hu hcomp
    (fun σ => pullB_smul_actB (etGaugeAt s ℓ σ.val) _ _ _)
    (fun σ => pullB_smul_actB (etGaugeAt s ℓ σ.val) _ _ _)

end Cube

variable [Cube.BettiPair] (B : SNC k)

local notation "bB" => B.bar.closedImm (iInf B.D)

/-- The kernel has no trivial subquotient after any finite-index restriction. -/
theorem noInvariants_kernel_snc (n a : ℤ) (hn : n = 2 * a) (A : Assertions k) :
    NoInvariantsOnKer (fun σ : H =>
      ((etGaugeAt s ℓ σ.val).chi⁻¹ ^ a) • (etGaugeAt s ℓ σ.val).actB (pair bB) n)
      (pullB (Sp.pt s) ℂ n (inCone (singleMap bB))) := by
  let := Fintype.ofFinite B.Label
  exact noInvariants_kernel_cube s ℓ H (B.bar.isClosedCube B.D) B.snc B.projective n a hn A

/-- For a smooth projective pair with simple normal crossings boundary,
an invariant functional on twisted compactly supported cohomology vanishes
on the kernel of the map to the compactification. -/
theorem vanish_on_kernel_snc (n a : ℤ) (hn : n = 2 * a) (A : Assertions k)
    (F : (pair bB).HB (Sp.pt s) ℂ n →ₗ[ℂ] ℂ)
    (hF : ∀ (σ : H) y,
      F ((((etGaugeAt s ℓ σ.val).chi⁻¹ ^ a) • (etGaugeAt s ℓ σ.val).actB (pair bB) n) y) = F y)
    (y) (hy : pullB (Sp.pt s) ℂ n (inCone (singleMap bB)) y = 0) : F y = 0 := by
  exact (noInvariants_kernel_snc s ℓ H B n a hn A).vanish F (fun σ z _ => hF σ z) y hy

end FieldBase
end Tate

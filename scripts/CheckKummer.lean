module

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import ComparatorChallenges.TateDivisors.Solution
import Tate.FieldGauge
import Tate.Geometry
import Tate.Specialization
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.PD.GaugeTheta
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Galois
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Hilbert90
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Checks on the Kummer formula and the direction of the Tate twist

Use the definitions in the solution. Comparator checks their agreement with
the short challenge. The vanishing criterion, equivariance and computation
of the twisted action on the projective line do not invoke the divisor
theorem. The last two tests apply the projective solution to this example.
-/

noncomputable section
namespace CheckKummer

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open Arith.Local Cell Deep KummerRoot Groups MumfordTate MumfordTate.Spec
open Tate Tate.FieldBase TateDivisors

variable {k L : Type} [Field k] [Field L] {X Y : Scheme.{0}}

/-- At finite level the class vanishes exactly for powers of line bundles,
with isomorphism of bundles in the conclusion. -/
theorem vanishing {n : ℕ} (q : Y ⟶ Sp L) (z : KummerRoot n L) (M : Y.Line) :
    kummer q z M = 0 ↔ ∃ N : Y.Line, (N ^ n).Isomorphic M :=
  (z.sp.pull q).c1_zero_iff M

variable [Algebra k L]

/-- At finite level, pullback multiplied by the positive cyclotomic scalar
agrees with the class of the conjugate line bundle. -/
theorem twist [IsAlgClosed L] [CharZero L] (f : X ⟶ Sp k) (ℓ : Nat.Primes) (n : ℕ) (z : KummerRoot (ℓ.val ^ n) L)
    (σ : Gal(L/k)) (M : (pullback f (Sp.map (algebraMap k L))).Line) :
    PadicInt.toZModPow n (cyclotomicCharacter L ℓ σ.toRingEquiv).val •
      Et.pullH (ZMod (ℓ.val ^ n)) (conjugate f σ) 2
        (kummer (pullback.snd _ _) z M) =
      kummer (pullback.snd _ _) z ((conjugate f σ).lineMap M) := by
  let u := Units.map (PadicInt.toZModPow n).toMonoidHom
    (cyclotomicCharacter L ℓ σ.toRingEquiv)
  have hz : z.map σ.toRingHom = z.twist u :=
    KummerRoot.ext <| cyclotomicCharacter.spec ℓ.val σ.toRingEquiv _ z.pow_eq_one
  rw [kummer_eq, kummer_eq, KummerRoot.pull_c1, ← KummerRoot.pull_comp, conjugate,
    pullback.lift_snd, KummerRoot.pull_comp, pull_sp, hz, ← twist_sp, ← twist_pull,
    KummerRoot.c1_twist]
  change u.val • ((u⁻¹).val • (_ : Et.cohom (ZMod (ℓ.val ^ n)) _ 2)) = _
  rw [smul_smul, Units.mul_inv, one_smul]

local instance : ArtinKit := Inputs.artin
local instance : ArchTateTheory := Inputs.archTate
local instance : EtTate := Inputs.etTate
local instance : Frames.Existence := Frames.Existence.assembled

local notation "P" => SFT.pline (Sp k)

/-- The comparison with the coordinate loop on the multiplicative group
gives a one-element basis. Twisting cancels the inverse cyclotomic scalar. -/
theorem projectiveLine [IsAlgClosed L] [Algebra.IsAlgebraic k L]
    (t : L →+* ℂ) (ℓ : Nat.Primes) :
    Nonempty (Module.Basis Unit ℚ_[ℓ] (Et.cohomQ (bar P L).X ℓ 2)) ∧
      ∀ σ : Gal(L/k), FieldBase.rhoTw P L ℓ σ = LinearMap.id := by
  let s := t.comp (algebraMap k L)
  let r : (single P).Frames s 2 Unit := Frames.ofB <|
    (Module.Basis.singleton Unit ℚ).map
      ((SFT.PlineH.generator (Sp.pt s) ℚ).trans (singleB (Sp.pt s) ℚ 2 P).symm)
  obtain ⟨b, -, hb⟩ := exists_twisted_basis P L t ℓ (s := s) rfl r
  refine ⟨⟨b⟩, fun τ => ?_⟩
  obtain ⟨σ, hσ⟩ := galAt_exists (s := s) (t := t) rfl τ
  let g := etGaugeAt s ℓ σ
  have h : g.ordinary P 2 = g.chi • LinearMap.id := LinearMap.ext g.ordinary_pline
  have e : (r.etAt ℓ σ).val.map (stdEmb ℓ) = g.chi • (1 : Matrix Unit Unit ℂ) := by
    change (r.lens.T (.et ℓ σ)).val = _
    rw [← etGaugeAt_gl, Gauge.val_gl, ← BaseGauge.toMatrix_ordinary, h, map_smul,
      LinearMap.toMatrix_id]
  have a : g.chi = (stdEmb ℓ ((cycQ ℓ (galCRes σ.val)).val : ℚ_[ℓ]))⁻¹ :=
    chi_etGaugeAt ℓ σ
  have ne : stdEmb ℓ ((cycQ ℓ (galCRes σ.val)).val : ℚ_[ℓ]) ≠ 0 := by
    exact (Units.map (stdEmb ℓ).toMonoidHom (Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom
      (cycQ ℓ (galCRes σ.val)))).ne_zero
  apply (LinearMap.toMatrix b b).injective
  apply Matrix.map_injective (stdEmb ℓ).injective
  dsimp only
  rw [← hb σ τ hσ, LinearMap.toMatrix_id, Matrix.map_one (stdEmb ℓ) (map_zero _) (map_one _)]
  ext i j
  have eij : stdEmb ℓ ((r.etAt ℓ σ).val i j) = g.chi * (1 : Matrix Unit Unit ℂ) i j :=
    congrArg (fun A : Matrix Unit Unit ℂ => A i j) e
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eij, a,
    ← mul_assoc, mul_inv_cancel₀ ne, one_mul]

open scoped TensorProduct nonZeroDivisors

/-- Integral cohomology is free of rank one. Its Tate twist is already
trivial over the base field, as seen by injection into the rationalization. -/
theorem projectiveLineZ [IsAlgClosed L] [Algebra.IsAlgebraic k L]
    (t : L →+* ℂ) (ℓ : Nat.Primes) :
    Nonempty (ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] Et.cohomZ (bar P L).X ℓ 2) ∧
      ∀ σ : Gal(L/k), rhoTwZ P L ℓ σ = LinearMap.id := by
  let s := t.comp (algebraMap k L)
  let d := (SFT.PlineH.generator (Sp.pt s) ℤ).trans (singleB (Sp.pt s) ℤ 2 P).symm
  let u := (d.trans (bettiBase P L t (s := s) rfl ℤ 2)).trans
    (singleB (Sp.pt t) ℤ 2 (bar P L))
  let e := ((TensorProduct.AlgebraTensorModule.rid ℤ ℤ_[ℓ] ℤ_[ℓ]).symm.trans
    (LinearEquiv.baseChange ℤ ℤ_[ℓ] _ _ u)).trans (integralBettiEtZ (bar P L) t ℓ)
  have hin : Function.Injective (Et.tower (bar P L).X ℓ 2).toRat := by
    intro x y h
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (ℤ_[ℓ])⁰ _).mp h
    apply e.symm.injective
    apply mul_left_cancel₀ (nonZeroDivisors.ne_zero c.property)
    exact (map_smul e.symm c.val x).symm.trans
      ((congrArg e.symm hc).trans (map_smul e.symm c.val y))
  refine ⟨⟨e⟩, fun σ => LinearMap.ext fun x => hin ?_⟩
  rw [toRat_rhoTwZ, (projectiveLine (k := k) t ℓ).2 σ]
  rfl

private theorem power {m : ℕ} (q : Y ⟶ Sp L) (z : KummerRoot m L)
    (M : Y.Line) (d : ℕ) : kummer q z (M ^ d) = d • kummer q z M := by
  rw [kummer_eq, kummer_eq]
  induction d with
  | zero =>
    rw [pow_zero, zero_smul]
    exact add_left_cancel <|
      ((z.sp.pull q).c1_mul 1 1).symm.trans (by rw [one_mul, add_zero])
  | succ d ih => rw [pow_succ, KummerRoot.c1_mul, ih, succ_nsmul]

/-- A bundle whose image generates a free rank-one tower has exact order
ℓ^n at every finite level. Use Kummer exactness to detect divisibility. -/
private theorem exactOrder (q : Y ⟶ Sp L) (ℓ : Nat.Primes) (z : Roots L ℓ)
    (c : Y.Line → Et.cohomZ Y ℓ 2) (level : ∀ M n, c M n = kummer q (z.z n) M)
    (e : Et.cohomZ Y ℓ 2 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (M : Y.Line) (hu : IsUnit (e (c M)))
    (n d : ℕ) : d • kummer q (z.z n) M = 0 ↔ ℓ.val ^ n ∣ d := by
  constructor
  · intro h
    rw [← power, vanishing] at h
    obtain ⟨N, hN⟩ := h
    have hd : (ℓ.val ^ n) • c N = d • c M := by
      apply ATower.Lim.ext
      intro i
      rw [ATower.Lim.nsmul_apply, ATower.Lim.nsmul_apply, level, level, ← power, ← power,
        kummer_eq, kummer_eq, KummerRoot.c1_eq _ hN]
    let r := PadicInt.toZModPow (p := ℓ.val) n
    have hm := congrArg r (congrArg e hd)
    rw [map_nsmul, map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, nsmul_eq_mul] at hm
    exact (ZMod.natCast_eq_zero_iff d _).mp ((hu.map r).mul_left_eq_zero.mp hm.symm)
  · intro h
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ.val ^ n)), (ZMod.natCast_eq_zero_iff _ _).mpr h,
      zero_smul]

private theorem unitInSpan {R V I : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup V] [Module R V] (c : I → V) (e : V ≃ₗ[R] R)
    (h : ∀ v, v ∈ Submodule.span R (Set.range c)) : ∃ i, IsUnit (e (c i)) := by
  by_contra! bad
  have hle : Submodule.span R (Set.range c) ≤
      Submodule.comap e.toLinearMap (IsLocalRing.maximalIdeal R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (bad i)
  have hu : e (e.symm 1) ∈ IsLocalRing.maximalIdeal R := hle (h (e.symm 1))
  rw [e.apply_symm_apply] at hu
  exact (IsLocalRing.mem_maximalIdeal _).mp hu isUnit_one


variable [CharZero k] [Algebra.EssFiniteType ℚ k]
  [IsAlgClosed L] [Algebra.IsAlgebraic k L]

private theorem witness (S : SchFT k) [Smooth S.π] [IsProjective S.π]
    (ℓ : Nat.Primes) (z : Roots L ℓ) (v : Et.cohomQ (bar S L).X ℓ 2)
    (hv : v ≠ 0) (hρ : ∀ σ : Gal(L/k), FieldBase.rhoTw S L ℓ σ v = v) :
    ∃ (M : S.X.Line) (n : ℕ), kummer (bar S L).π (z.z n)
      ((cart S L).hom.lineMap M) ≠ 0 := by
  obtain ⟨c, ⟨level, fixed, -⟩, -⟩ := (TateDivisors.projective S.π L ℓ).2 z
  have mem := (fixed v).mp (by
    intro σ
    dsimp only
    rw [conjugate_eq S σ]
    exact hρ σ)
  by_contra! zero
  apply hv
  change v ∈ (⊥ : Submodule ℚ_[ℓ] (Et.cohomQ (bar S L).X ℓ 2))
  refine Submodule.span_le.mpr ?_ mem
  rintro _ ⟨M, rfl⟩
  have hc : c ((cart S L).hom.lineMap M) = 0 :=
    ATower.Lim.ext fun n => (level _ n).trans (zero M n)
  exact (congrArg (Et.tower (bar S L).X ℓ 2).toRat hc).trans (map_zero _)

/-- Actual application of the Comparator endpoint. Some ground-field
line bundle has nonzero geometric Kummer class at some finite level. -/
theorem projectiveLineWitness (ℓ : Nat.Primes) :
    ∃ (M : (P).X.Line) (n : ℕ), ∀ z : KummerRoot (ℓ.val ^ n) L,
      kummer (bar P L).π z ((cart P L).hom.lineMap M) ≠ 0 := by
  obtain ⟨t⟩ := exists_complex_embedding (k := k) L
  obtain ⟨⟨b⟩, hρ⟩ := projectiveLine (k := k) t ℓ
  obtain ⟨M, n, hn⟩ := witness P ℓ (analyticRoots t ℓ) (b ()) (b.ne_zero ())
    (fun σ => LinearMap.congr_fun (hρ σ) _)
  refine ⟨M, n, fun z hz => hn ?_⟩
  exact (vanishing ..).mpr ((vanishing ..).mp hz)

private theorem orders (S : SchFT k) [Smooth S.π] [IsProjective S.π]
    (ℓ : Nat.Primes) (z : Roots L ℓ) (e : ℤ_[ℓ] ≃ₗ[ℤ_[ℓ]] Et.cohomZ (bar S L).X ℓ 2)
    (hρ : ∀ σ : Gal(L/k), rhoTwZ S L ℓ σ = LinearMap.id) :
    ∃ M : (bar S L).X.Line, ∀ n d : ℕ,
      d • kummer (bar S L).π (z.z n) M = 0 ↔ ℓ.val ^ n ∣ d := by
  obtain ⟨c, ⟨level, _, _, geom⟩, -⟩ := (TateDivisors.projective S.π L ℓ).2 z
  obtain ⟨M, hM⟩ := unitInSpan c e.symm fun v => (geom v).mp (by
    apply (Set.finite_singleton v).subset
    rintro _ ⟨σ, rfl⟩
    apply Set.mem_singleton_iff.mpr
    dsimp only
    rw [conjugate_eq S σ]
    exact LinearMap.congr_fun (hρ σ) v)
  exact ⟨M, exactOrder (bar S L).π ℓ z c level e.symm M hM⟩

/-- One geometric bundle works simultaneously at all levels. -/
theorem projectiveLineOrders (ℓ : Nat.Primes) :
    ∃ M : (bar P L).X.Line, ∀ (n : ℕ) (z : KummerRoot (ℓ.val ^ n) L) (d : ℕ),
      d • kummer (bar P L).π z M = 0 ↔ ℓ.val ^ n ∣ d := by
  obtain ⟨t⟩ := exists_complex_embedding (k := k) L
  obtain ⟨⟨e⟩, hρ⟩ := projectiveLineZ (k := k) t ℓ
  obtain ⟨M, hM⟩ := orders P ℓ (analyticRoots t ℓ) e hρ
  refine ⟨M, fun n z d => ?_⟩
  rw [← hM n d, ← power, ← power, vanishing, vanishing]

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``vanishing, ``twist, ``projectiveLine, ``projectiveLineZ,
      ``projectiveLineWitness, ``projectiveLineOrders] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

end CheckKummer

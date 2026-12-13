module

public import Tate.Generated
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Coords
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Along
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Exact
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Galois
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Transport
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtCross
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Étale gauges over embedded fields

The étale slots in the specialization theorem define a single gauge on
all cells over a field embedded in ℂ. We check the shift and product laws
by comparing the two complex places of the geometric fiber. We then
compute the gauge character by base change of the multiplicative group
from ℚ. This allows the use of gauge identities on relative cohomology.
-/

public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory MonoidalCategory AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open Arith.Local Cell Groups MumfordTate MumfordTate.Spec

variable {K : Type} [Field K] {s : K →+* ℂ}
  {X Y : Cell (SchFT K)} {i j d : ℤ}
  {l m n : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m]
  [DecidableEq n] [Fintype n]

variable [ArtinKit] (ℓ : Nat.Primes) (σ : GalAt s)

private theorem etAt_shift (e : d + j = i)
    (a : (X.shift d).Frames s i m) (b : X.Frames s j n) :
    shiftMat s e a.b b.b * (a.lens.T (.et ℓ σ)).val =
      (b.lens.T (.et ℓ σ)).val * shiftMat s e a.b b.b := by
  rw [a.lens_et, b.lens_et]
  apply etTransC_stdEmb
  let f := X.bc (Sp.map s)
  have h := galAt_place σ⁻¹
  have h' := galAt_place (s := s) 1
  have w := ((f.shift d).expresses_etAt a ℓ σ h h'
    (fun _ => σ.val.apply_symm_apply _)).map
    ((X.bch _).shiftETX (SFT.forget _) ℓ e).toLinearMap
  simp only [LinearEquiv.coe_coe, Along.shiftETX_etLift] at w
  exact (w.square (b.expresses_etAt ℓ σ)
    ((Expresses.toMatrix a.b b.b _).mapₛₗ _)
    ((Expresses.toMatrix a.b b.b _).mapₛₗ _)
    ((X.isCart_bc _).etBasis b ℓ h').linearIndependent).symm

private theorem etAt_cross (e : i + j = d)
    (a : X.Frames s i l) (b : Y.Frames s j m) (c : (X ⊗ Y).Frames s d n) :
    crossMat s e a.b b.b c.b * (glTens (a.lens.T (.et ℓ σ), b.lens.T (.et ℓ σ))).val =
      (c.lens.T (.et ℓ σ)).val * crossMat s e a.b b.b c.b := by
  rw [a.lens_et, b.lens_et, c.lens_et, ← map_glTens]
  apply etTransC_stdEmb
  let f := X.bc (Sp.map s)
  let g := Y.bc (Sp.map s)
  have h := galAt_place σ⁻¹
  have h' := galAt_place (s := s) 1
  have w := (a.expresses_etAt ℓ σ).pair (b.expresses_etAt ℓ σ) (crossET ℓ e)
  simp only [← Along.etLift_crossB] at w
  exact (w.square ((f.prod g).expresses_etAt c ℓ σ h h' (fun _ => σ.val.apply_symm_apply _))
    ((Expresses.toMatrix_lift a.b b.b c.b _).mapₛₗ _)
    ((Expresses.toMatrix_lift a.b b.b c.b _).mapₛₗ _)
    (((X.isCart_bc _).prod (Y.isCart_bc _)).etBasis c ℓ h').linearIndependent).symm

omit [ArtinKit] in
private theorem pullET_mul {L : Type} [Field L] [Algebra K L] {A : Cell (SchFT L)}
    {f : A.Along X (Sp.map (algebraMap K L))} (hf : f.IsCart)
    (i : ℤ) (σ τ : Gal(L/K)) :
    (galoisAlong hf (σ * τ)).pullET ℓ i =
      (galoisAlong hf σ).pullET ℓ i ∘ₗ (galoisAlong hf τ).pullET ℓ i := by
  rw [galois_mul]
  erw [Along.pullET, Along.pullEtTower_comp', Deep.ATower.Hom.comp_rat]

/-- Composition is computed on the common geometric fiber over ℂ. -/
theorem etAt_mul (τ : GalAt s) (r : X.Frames s i n) :
    r.etAt ℓ (σ * τ) = r.etAt ℓ σ * r.etAt ℓ τ := by
  let := s.toAlgebra
  let f : GalAt s →* Gal(ℂ/K) :=
    { toFun g := { g.val with commutes' := g.property }
      map_one' := rfl
      map_mul' _ _ := rfl }
  have h : (Sp.map (algebraMap K ℂ)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt s :=
    galAt_place (s := s) 1
  have hf := X.isCart_bc (Sp.map (algebraMap K ℂ))
  obtain ⟨b, -, hb⟩ := etAt_galois hf r ℓ h
  apply Units.ext
  rw [Units.val_mul, hb σ (f σ) (fun _ => rfl), hb τ (f τ) (fun _ => rfl),
    hb (σ * τ) (f σ * f τ) (fun _ => rfl), ← LinearMap.toMatrix_comp, pullET_mul]

variable [ArchTheory] [Frames.Existence]

private def etCoords : Gauge.Coords s where
  Frame X i m := X.Frames s i m
  exists_frame X i := ⟨.of _, ⟨X.frames s i⟩⟩
  b := Frames.b
  mat r := r.lens.T (.et ℓ σ)
  pull f a b := (lens_pull a b f).comm _
  shift h a b := etAt_shift ℓ σ h a b
  cross h a b c := etAt_cross ℓ σ h a b c

/-- The étale action at an automorphism of ℂ fixing the embedded base. -/
def etGaugeAt (s : K →+* ℂ) (ℓ : Nat.Primes) (σ : GalAt s) : Gauge s :=
  (etCoords ℓ σ).gauge

theorem etGaugeAt_gl (r : X.Frames s i n) :
    (etGaugeAt s ℓ σ).gl X i r.b = r.lens.T (.et ℓ σ) :=
  (etCoords ℓ σ).gl_gauge (m := .of n) r

/-- In any Betti frame the action on complex cohomology is the étale slot. -/
theorem etGaugeAt_matrix (r : X.Frames s i n) :
    (r.lens.T (.et ℓ σ)).val =
      LinearMap.toMatrix r.bcBasis r.bcBasis ((etGaugeAt s ℓ σ).actB X i) := by
  rw [← etGaugeAt_gl, Gauge.val_gl, Frames.bcBasis, BaseGauge.matrix_actB]

omit [ArtinKit] [ArchTheory] [Frames.Existence] in
private theorem act_eq_of_gl_eq {g h : Gauge s} (b : X.BBasis s i n)
    (e : g.gl X i b = h.gl X i b) : g.act X i = h.act X i := by
  apply (LinearMap.toMatrix (b.baseChange ℂ) (b.baseChange ℂ)).injective
  exact congrArg Units.val e

theorem etGaugeAt_mul (τ : GalAt s) :
    etGaugeAt s ℓ (σ * τ) = etGaugeAt s ℓ σ * etGaugeAt s ℓ τ := by
  refine Gauge.ext (funext fun X => funext fun i => ?_)
  let r := X.frames s i
  apply act_eq_of_gl_eq r.b
  rw [Gauge.mul_gl, etGaugeAt_gl, etGaugeAt_gl, etGaugeAt_gl,
    r.lens_et, r.lens_et, r.lens_et, etAt_mul, map_mul]

/-- The Galois action on all cells, packaged as a homomorphism of groups. -/
@[expose] def etGaugeHom (s : K →+* ℂ) (ℓ : Nat.Primes) : GalAt s →* Gauge s :=
  .mk' (etGaugeAt s ℓ) (fun g h => etGaugeAt_mul ℓ g h)

@[simp] theorem etGaugeHom_apply : etGaugeHom s ℓ σ = etGaugeAt s ℓ σ := rfl

omit [ArtinKit] [ArchTheory] [Frames.Existence] in
private theorem gm_gl (g : Gauge s) (b : (single (Gm K)).BBasis s 1 Unit) :
    (g.gl (single (Gm K)) 1 b).val () () = g.chi := by
  have h : g.act (single (Gm K)) 1 = g.chi • LinearMap.id := LinearMap.ext g.act_Gm
  rw [Gauge.val_gl, BaseGauge.matrix, h, map_smul, LinearMap.toMatrix_id,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The cohomological gauge character is the inverse cyclotomic character. -/
theorem chi_etGaugeAt [EtTate] :
    (etGaugeAt s ℓ σ).chi = (stdEmb ℓ ((cycQ ℓ (galCRes σ.val)).val : ℚ_[ℓ]))⁻¹ := by
  let := s.charZero
  let s₀ := algebraMap ℚ ℂ
  have e : s.comp (algebraMap ℚ K) = s₀ := Subsingleton.elim ..
  let a : (single (Gm ℚ)).Frames s₀ 1 Unit := Frames.ofB (Gm.hbBasis (Sp.pt s₀) ℚ)
  let f := Gm.cart (Sp.map (algebraMap ℚ K))
  let b := a.along (Along.isCart_singleCart f) e
  have w := (lens_along a b (galAt_le e) (Along.singleCart f) e).comm (.et ℓ σ)
  rw [Frames.pullMat_along, one_mul, mul_one] at w
  rw [← gm_gl _ b.b, etGaugeAt_gl, ← w]
  change (a.lens.T (.et ℓ (Subgroup.inclusion (galAt_le e) σ))).val () () = _
  rw [a.lens_et, a.etAt_eq_etTrans ℓ _ .rat]
  change (single (Gm ℚ)).etTransC ℓ (galCRes σ.val) a.b a.b () () = _
  rw [← etGauge_gl_rat, gm_gl, chi_etGauge_rat]

/-- Matrix comparison for all twists, including twists on relative cells.
The endomorphism on the right is the action on twisted Betti cohomology. -/
theorem etGaugeAt_twist [EtTate] (r : X.Frames s i n) (a : ℤ) :
    ((r.lens.tateTwist (tateLens s) a).T (.et ℓ σ)).val =
      LinearMap.toMatrix r.bcBasis r.bcBasis
        (((etGaugeAt s ℓ σ).chi⁻¹ ^ a) • (etGaugeAt s ℓ σ).actB X i) := by
  rw [RSys.tateTwist_T, gl_smul_val, Units.val_zpow_eq_zpow_val, tateLens_et,
    etGaugeAt_matrix, map_smul, chi_etGaugeAt, inv_inv]

end Tate.FieldBase

module

public import Tate.FieldChern
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Exact
public import OAI.NumberTheory.Transcendence.Geo.Log.Comparison

/-!
# Geometric Galois action and the matrices in the specialization theorem

For an extension L/k the Galois action on the base change of X acts on
cohomology by pullback. Over an algebraically closed field L embedded in ℂ,
we identify its Tate twist with the étale matrices at the induced embedding
of k. The basis is the image of the original Betti basis under base change
and Artin comparison, on ordinary étale cohomology of the geometric fiber.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open Arith.Local Cell Deep Groups MumfordTate.Spec

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]

abbrev bar : SchFT L := X.baseChange (Sp.map (algebraMap k L))

abbrev cart : SFT.Cart (Sp.map (algebraMap k L)) (bar X L) X := X.cart _

/-- Automorphism of the base change induced by an automorphism of L over k. -/
def act (τ : Gal(L/k)) : (bar X L).X ⟶ (bar X L).X :=
  ((cart X L).act (Sp.map τ.toRingHom) (galois_sq τ)).hom

@[reassoc (attr := simp)]
theorem act_cart (τ : Gal(L/k)) : act X L τ ≫ (cart X L).hom = (cart X L).hom :=
  (cart X L).act_hom _ _

@[reassoc (attr := simp)]
theorem act_π (τ : Gal(L/k)) :
    act X L τ ≫ (bar X L).π = (bar X L).π ≫ Sp.map τ.toRingHom :=
  ((cart X L).act (Sp.map τ.toRingHom) (galois_sq τ)).over

theorem act_one : act X L 1 = 𝟙 _ := by
  refine (cart X L).pb.hom_ext (by simp) ?_
  rw [act_π, show (1 : Gal(L/k)).toRingHom = RingHom.id _ from rfl,
    Sp.map_id, Category.comp_id, Category.id_comp]

theorem act_mul (σ τ : Gal(L/k)) : act X L (σ * τ) = act X L σ ≫ act X L τ := by
  refine (cart X L).pb.hom_ext (by simp) ?_
  rw [act_π, Category.assoc, act_π, act_π_assoc, ← Sp.map_comp]
  rfl

section Twist

variable (ℓ : Nat.Primes)

/-- Galois action on H² with twist (1). Here L can in particular be an
algebraic closure of a characteristic-zero field k. -/
def rhoTw : Gal(L/k) →* Module.End ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ 2) where
  toFun τ := ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 (act X L τ)
  map_one' := by
    rw [map_one, Units.val_one, PadicInt.coe_one, one_smul, act_one,
      Et.pullQ, Et.pullTower_id, ATower.Hom.id_rat]
    rfl
  map_mul' σ τ := by
    rw [map_mul, Units.val_mul, PadicInt.coe_mul, act_mul,
      Et.pullQ, Et.pullTower_comp, ATower.Hom.comp_rat]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.comp_apply,
      map_smul, smul_smul]
    rw [mul_comm]

theorem rhoTw_apply (τ : Gal(L/k)) (v) :
    rhoTw X L ℓ τ v = ((cyclo k L ℓ τ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 (act X L τ) v := rfl

end Twist

variable (t : L →+* ℂ) (ℓ : Nat.Primes)

/-- Equivariance of the first Chern class in the chosen Tate coordinates. -/
theorem rhoTw_c1Q [IsAlgClosed L] (τ : Gal(L/k)) (M : (bar X L).X.Line) :
    rhoTw X L ℓ τ (c1Q (bar X L) t ℓ M) =
      c1Q (bar X L) t ℓ ((act X L τ).lineMap M) :=
  c1Q_pull (bar X L) t ℓ (Z := bar X L) _ τ (act_π X L τ) M

theorem rhoTw_ground [IsAlgClosed L] (τ : Gal(L/k)) (M : X.X.Line) :
    rhoTw X L ℓ τ (c1Q (bar X L) t ℓ ((cart X L).hom.lineMap M)) =
      c1Q (bar X L) t ℓ ((cart X L).hom.lineMap M) := by
  rw [rhoTw_c1Q, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, act_cart]

attribute [local implicit_reducible] SFT.forget

/-- On a single cell the operation used in the comparison theorem is the
usual pullback on ordinary étale cohomology. -/
theorem singleETX_galois (i : ℤ) (τ : Gal(L/k)) (x) :
    singleETX (SFT.forget _) ℓ i (bar X L)
      ((galoisAlong (Along.isCart_singleCart (cart X L)) τ).pullET ℓ i x) =
    Et.pullQ ℓ i (act X L τ) (singleETX (SFT.forget _) ℓ i (bar X L) x) := by
  have he : galoisAlong (Along.isCart_singleCart (cart X L)) τ =
      Along.single _ (act X L τ) (act_π X L τ) :=
    Along.act_singleCart (cart X L) _ (galois_sq τ)
  rw [he]
  have h := Along.singleEtTowerX_pullEtTower ℓ i (act X L τ) (act_π X L τ)
  simpa only [ATower.Hom.comp_rat, LinearMap.comp_apply, singleETX_apply,
    Along.pullET, Et.pullQ] using DFunLike.congr_fun (congrArg ATower.Hom.rat h) x

variable {s : k →+* ℂ} (ht : t.comp (algebraMap k L) = s)

/-- Betti base change for a compatible pair of embeddings. -/
def bettiBase (R : Type) [CommRing R] (i : ℤ) :
    (single X).HB (Sp.pt s) R i ≃ₗ[R] (single (bar X L)).HB (Sp.pt t) R i :=
  (Along.isCart_singleCart (cart X L)).pullBEquiv R i (Geo.hol_pt_comp ht)

theorem bettiBase_apply (R : Type) [CommRing R] (i : ℤ) (x) :
    bettiBase X L t ht R i x =
      (Along.singleCart (cart X L)).pullB R i (Geo.hol_pt_comp ht) x := rfl

/-- Extension of rational Betti classes to the ordinary ℓ-adic cohomology
of the base change, using the embedding t. -/
def etLift :
    (single X).HB (Sp.pt s) ℚ 2 →ₛₗ[algebraMap ℚ ℚ_[ℓ]] Et.cohomQ (bar X L).X ℓ 2 :=
  (singleETX (SFT.forget _) ℓ 2 (bar X L)).toLinearMap.comp
    ((Along.singleCart (cart X L)).etLift ℓ 2 (Geo.hol_pt_comp ht))

theorem etLift_apply (x) :
    etLift X L t ℓ ht x = singleETX (SFT.forget _) ℓ 2 (bar X L)
      ((single (bar X L)).BET (Sp.pt t) ℓ 2 (bettiBase X L t ht ℚ 2 x)) := rfl

/-- The matrix of the actual Galois representation in the compared Betti
basis agrees with the twisted étale matrix at each compatible automorphism. -/
theorem exists_twisted_basis [ArtinKit] [IsAlgClosed L]
    {n : Type} [DecidableEq n] [Fintype n] (r : (single X).Frames s 2 n) :
    ∃ b : Module.Basis n ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ 2),
      (∀ j, b j = etLift X L t ℓ ht (r.b j)) ∧
      ∀ (σ : GalAt s) (τ : Gal(L/k)), (∀ x, σ.val (t x) = t (τ x)) →
        ((cycQ ℓ (galCRes σ.val)).val : ℚ_[ℓ]) • (r.etAt ℓ σ).val =
          LinearMap.toMatrix b b (rhoTw X L ℓ τ) := by
  let e := singleETX (SFT.forget _) ℓ 2 (bar X L)
  obtain ⟨b, hb, hb'⟩ :=
    etAt_galois (Along.isCart_singleCart (cart X L)) r ℓ (Geo.hol_pt_comp ht)
  refine ⟨b.map e, ?_, ?_⟩
  · intro j
    rw [Module.Basis.map_apply, hb]
    rfl
  intro σ τ h
  rw [cycQ_galCRes t ℓ σ.val τ h, hb' σ τ h]
  ext i j
  rw [Matrix.smul_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Module.Basis.map_apply, rhoTw_apply, map_smul, Finsupp.smul_apply]
  unfold e
  rw [← singleETX_galois, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

end Tate.FieldBase

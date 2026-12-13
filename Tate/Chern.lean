module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Et
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-!
# The geometric first Chern class

At each finite level we use the Kummer boundary, with the Tate twist
trivialized by the root of unity mapping to exp(2πi/ℓⁿ). The resulting
classes form a compatible system. The cyclotomic character in the
pullback formula accounts for the change of trivialization.

The comparison proofs use the finite-level comparison for line bundles
and the reductions of the integral Artin comparison map on singleton cells.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.Transcendence.Deep
open OAI.NumberTheory.Transcendence.KummerRoot

namespace Tate

variable (X : SchFT qbar) (ℓ : Nat.Primes)

attribute [local irreducible] CxSh.god CxSh.Arrow.rg Cx.Hom.H CxSh.Hom.rg CxSh.sectionCx

/-- The integral ℓ-adic Chern class in the standard coordinates for the Tate twist. -/
def c1Z (L : X.X.Line) : Et.cohomZ X.X ℓ 2 where
  val n := ((tateZeta (ℓ.val ^ n)).sp.pull X.π).c1 L
  compat {m n} h := by
    have e := ((tateZeta (ℓ.val ^ n)).sp.pull X.π).c1_lower L (pow_dvd_pow ℓ.val h)
    rw [lower_pull, lower_sp, lower_tateZeta] at e
    exact e.symm

theorem c1Z_apply (L : X.X.Line) (n : ℕ) :
    c1Z X ℓ L n = ((tateZeta (ℓ.val ^ n)).sp.pull X.π).c1 L := rfl

theorem c1Z_eq {L M : X.X.Line} (h : L.Isomorphic M) : c1Z X ℓ L = c1Z X ℓ M :=
  ATower.Lim.ext fun n => KummerRoot.c1_eq ((tateZeta (ℓ.val ^ n)).sp.pull X.π) h

theorem c1Z_mul (L M : X.X.Line) : c1Z X ℓ (L * M) = c1Z X ℓ L + c1Z X ℓ M :=
  ATower.Lim.ext fun n => KummerRoot.c1_mul ((tateZeta (ℓ.val ^ n)).sp.pull X.π) L M

/-- An arbitrary pullback over a Galois automorphism, in integral Tate coordinates. -/
theorem c1Z_pull {Y : SchFT qbar} (f : Y.X ⟶ X.X) (σ : GQ)
    (hf : f ≫ X.π = Y.π ≫ Sp.map σ.toAlgHom.toRingHom) (L : X.X.Line) :
    (cycQ ℓ σ).val • Et.pullZ ℓ 2 f (c1Z X ℓ L) = c1Z Y ℓ (f.lineMap L) := by
  refine ATower.Lim.ext fun n => ?_
  let b := Units.map (PadicInt.toZModPow n).toMonoidHom (cycQ ℓ σ)
  change b.val • Et.pullH (ZMod (ℓ.val ^ n)) f 2 (c1Z X ℓ L n) = c1Z Y ℓ (f.lineMap L) n
  rw [c1Z_apply, c1Z_apply, KummerRoot.pull_c1, ← KummerRoot.pull_comp, hf,
    KummerRoot.pull_comp, pull_sp, map_tateZeta, ← twist_sp, ← twist_pull, KummerRoot.c1_twist]
  change b.val • ((b⁻¹).val • (_ : Et.cohom (ZMod (ℓ.val ^ n)) Y.X 2)) = _
  rw [smul_smul, Units.mul_inv, one_smul]

/-- The rational ℓ-adic Chern class of an algebraic line bundle. -/
def c1Q (L : X.X.Line) : Et.cohomQ X.X ℓ 2 :=
  (Et.tower X.X ℓ 2).toRat (c1Z X ℓ L)

theorem c1Q_eq {L M : X.X.Line} (h : L.Isomorphic M) : c1Q X ℓ L = c1Q X ℓ M :=
  congrArg (Et.tower X.X ℓ 2).toRat (c1Z_eq X ℓ h)

theorem c1Q_mul (L M : X.X.Line) : c1Q X ℓ (L * M) = c1Q X ℓ L + c1Q X ℓ M := by
  unfold c1Q
  rw [c1Z_mul, map_add]

/-- The first Chern class commutes with the Tate-twisted Galois action. -/
theorem c1Q_pull {Y : SchFT qbar} (f : Y.X ⟶ X.X) (σ : GQ)
    (hf : f ≫ X.π = Y.π ≫ Sp.map σ.toAlgHom.toRingHom) (L : X.X.Line) :
    ((cycQ ℓ σ).val : ℚ_[ℓ]) • Et.pullQ ℓ 2 f (c1Q X ℓ L) = c1Q Y ℓ (f.lineMap L) := by
  unfold c1Q
  rw [Et.pullQ, ATower.Hom.rat_toRat,
    show ((cycQ ℓ σ).val : ℚ_[ℓ]) = algebraMap _ _ (cycQ ℓ σ).val from rfl,
    IsScalarTower.algebraMap_smul, ← map_smul]
  exact congrArg (Et.tower Y.X ℓ 2).toRat (c1Z_pull X ℓ (Y := Y) f σ hf L)

local notation "sAlg" => Sp.pt (algebraMap qbar ℂ)

open OAI.NumberTheory.Transcendence.Cell

attribute [local implicit_reducible] SFT.forget
variable [ArtinKit] [Betti.AnRegular]

/-- Integral Artin comparison takes the Betti Chern class to the Kummer system. -/
theorem single_BETZ_c1 (L : X.X.Line) :
    singleETZX (SFT.forget _) ℓ 2 X
      ((single X).BETZ sAlg ℓ 2 ((singleB sAlg ℤ 2 X).symm (X.c1 sAlg L))) =
    c1Z X ℓ L := by
  refine ATower.Lim.ext fun n => (Arch.bijective_EB X sAlg (ℓ.val ^ n) 2).1 ?_
  erw [single_EB_BETZ, LinearEquiv.apply_symm_apply, c1Z_apply]
  symm
  refine KummerRoot.EB_c1 (tateZeta (ℓ.val ^ n)) X sAlg ?_ L
  rw [Sp.toRingHom_pt, ζ_tateZeta]
  exact coe_tateRoot _

/-- Rational Artin comparison takes the Betti Chern class to the ℓ-adic Chern class. -/
theorem single_BET_c1 (L : X.X.Line) :
    singleETX (SFT.forget _) ℓ 2 X
      ((single X).BET sAlg ℓ 2
        ((single X).castB sAlg 2 ℤ ℚ ((singleB sAlg ℤ 2 X).symm (X.c1 sAlg L)))) =
    c1Q X ℓ L := by
  rw [BET_castB, singleETX_apply, ATower.Hom.rat_toRat, ← singleETZX_apply,
    single_BETZ_c1, c1Q]
  rfl

end Tate

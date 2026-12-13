module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerCocycle
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
public import Tate.Divisors

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence KummerRoot

namespace TateDivisors

local instance (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.2⟩

/-- A compatible primitive root of unity of order ℓ^n at every level n. -/
structure Roots (L : Type) [Field L] (ℓ : Nat.Primes) where
  z : ∀ n : ℕ, KummerRoot (ℓ.val ^ n) L
  compat : ∀ {m n : ℕ} (h : m ≤ n), (z n).lower (pow_dvd_pow ℓ.val h) = z m

variable {k L : Type} [Field k] [Field L] {X Y : Scheme.{0}}

/-- A line bundle gives a degree-one class in the sheaf of units. Take
the coboundary of a local frame at each point and pull the class from
the Zariski site to the small étale site. -/
def frames (M : Y.Line) : (UnitsSh Y).H 1 :=
  let frame (u : Y.Rawˣ) : Y.𝒪.unitsAb.D0 :=
    fun x => Additive.ofMul (Units.map (Pi.evalRingHom Y.𝒪 x).toMonoidHom u)
  let cocycle : Y.𝒪.unitsAb.D1 :=
    fun x => Y.𝒪.unitsAb.δ0 (frame (M.exists_frame x).choose) x
  (AbSh.Arrow.ofHom (EtSite.zar Y) (EtO.zar Y).unitsAb).H 1 (Y.𝒪.unitsAb.clLow cocycle)

/-- Trivialize μ_N by z. Use the negative connecting map of the Kummer
sequence, the sign corresponding to the frame convention above. -/
def kummer {N : ℕ} (π : Y ⟶ Sp L) (z : KummerRoot N L) (M : Y.Line) :
    Et.cohom (ZMod N) Y 2 :=
  let e := z.sp.pull π
  let seq : AbSh.ShortExact e.expSh (powSh Y N) :=
    ⟨e.expSh_injective, e.expSh_exact, e.powSh_surjective⟩
  Neg.neg ((AbSh.single.toConst (EtSite Y) 0 (ZMod N)).rg.H 2 (seq.conn (rfl : (1 : ℤ) + 1 = 2) (frames M)))

variable [Algebra k L]

/-- Pullback along this map is the geometric Galois action before twisting. -/
def conjugate (f : X ⟶ Sp k) (σ : Gal(L/k)) :
    pullback f (Sp.map (algebraMap k L)) ⟶ pullback f (Sp.map (algebraMap k L)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Sp.map σ.toRingHom) (by
    rw [Category.assoc, ← Sp.map_comp, show σ.toRingHom.comp (algebraMap k L) =
      algebraMap k L from RingHom.ext σ.commutes]
    exact pullback.condition)

/-- Exact Tate assertions on X over k, with algebraic closure L. Each choice
of roots determines one integral class map with the indicated components.
Over ℚℓ the fixed vectors are spanned by classes of line bundles on X. Over
ℚℓ and ℤℓ the vectors of finite orbit are spanned by geometric classes. -/
def Assertions (f : X ⟶ Sp k) (L : Type) [Field L] [Algebra k L] (ℓ : Nat.Primes) : Prop :=
  let b := Sp.map (algebraMap k L)
  let Y := pullback f b
  let p := pullback.fst f b
  let q := pullback.snd f b
  let χ := fun σ : Gal(L/k) => (cyclotomicCharacter L ℓ σ.toRingEquiv).val
  let ρ := fun (σ : Gal(L/k)) (v : Et.cohomQ Y ℓ 2) =>
    (χ σ : ℚ_[ℓ]) • Et.pullQ ℓ 2 (conjugate f σ) v
  let ρZ := fun (σ : Gal(L/k)) (v : Et.cohomZ Y ℓ 2) =>
    χ σ • Et.pullZ ℓ 2 (conjugate f σ) v
  Nonempty (Roots L ℓ) ∧ ∀ z : Roots L ℓ, ∃! c : Y.Line → Et.cohomZ Y ℓ 2,
    (∀ M n, c M n = kummer q (z.z n) M) ∧
    (let cQ := fun M => (Et.tower Y ℓ 2).toRat (c M)
     (∀ v, (∀ σ, ρ σ v = v) ↔
       v ∈ Submodule.span ℚ_[ℓ] (Set.range fun M : X.Line => cQ (p.lineMap M))) ∧
     (∀ v, (Set.range fun σ => ρ σ v).Finite ↔
       v ∈ Submodule.span ℚ_[ℓ] (Set.range cQ)) ∧
     (∀ v, (Set.range fun σ => ρZ σ v).Finite ↔
       v ∈ Submodule.span ℤ_[ℓ] (Set.range c)))


open Deep Tate.FieldBase

/-- The roots used by the comparison argument. -/
def analyticRoots [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes) : Roots L ℓ where
  z n := normalizedRoot t (ℓ.val ^ n)
  compat h := lower_normalizedRoot t (pow_dvd_pow ℓ.val h)

/-- Two systems of roots differ by a single ℓ-adic unit. -/
theorem changeRoots {ℓ : Nat.Primes} (z w : Roots L ℓ) :
    ∃ a : ℤ_[ℓ]ˣ, ∀ n, (z.z n).twist (Units.map
      (PadicInt.toZModPow n).toMonoidHom a) = w.z n := by
  choose u hu using fun n => (z.z n).exists_twist (w.z n)
  have h {m n : ℕ} (hm : m ≤ n) :
      Units.map (ZMod.castHom (pow_dvd_pow ℓ.val hm) (ZMod (ℓ.val ^ m))).toMonoidHom
        (u n) = u m := by
    apply Units.ext
    apply (z.z m).exp_injective
    change (z.z m).exp (ZMod.castHom (pow_dvd_pow ℓ.val hm) (ZMod (ℓ.val ^ m)) (u n).val) = _
    rw [← z.compat hm, exp_lower, ← unit_twist, hu, ← unit_lower _ (pow_dvd_pow ℓ.val hm),
      w.compat hm, z.compat hm, ← unit_twist, hu]
  let x : (ATower.base ℓ.val).Lim :=
    ⟨fun n => (u n).val, fun {_ _} hm => congrArg Units.val (h hm)⟩
  let y : (ATower.base ℓ.val).Lim :=
    ⟨fun n => ((u n)⁻¹).val, fun {_ _} hm => congrArg Units.val
      ((map_inv _ _).trans (congrArg Inv.inv (h hm)))⟩
  obtain ⟨a, ha⟩ := (ATower.baseLift_bijective ℓ.val).2 x
  obtain ⟨b, hb⟩ := (ATower.baseLift_bijective ℓ.val).2 y
  have e (n : ℕ) : PadicInt.toZModPow n a = (u n).val :=
    congrArg (fun r => r.val n) ha
  have d (n : ℕ) : PadicInt.toZModPow n b = ((u n)⁻¹).val :=
    congrArg (fun r => r.val n) hb
  have hab : a * b = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_mul, e, d, Units.mul_inv, map_one]
  let v : ℤ_[ℓ]ˣ := ⟨a, b, hab, (mul_comm _ _).trans hab⟩
  refine ⟨v, fun n => ?_⟩
  rw [show Units.map (PadicInt.toZModPow n).toMonoidHom v = u n from Units.ext (e n), hu]

theorem kummer_eq {N : ℕ} (π : Y ⟶ Sp L) (z : KummerRoot N L) (M : Y.Line) :
    kummer π z M = (z.sp.pull π).c1 M := rfl

theorem conjugate_eq (S : SchFT k) (σ : Gal(L/k)) :
    conjugate S.π σ = act S L σ := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst ..).trans (act_cart S L σ).symm
  · exact (pullback.lift_snd ..).trans (act_π S L σ).symm

/-- Rescaling every generator by the same unit preserves the span. -/
theorem span_units {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (a : Rˣ) (g : I → V) :
    Submodule.span R (Set.range fun i => a.val • g i) = Submodule.span R (Set.range g) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h : a.val • g i ∈ Submodule.span R (Set.range fun j => a.val • g j) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h' := Submodule.smul_mem _ (a⁻¹).val h
    rw [smul_smul, Units.inv_mul, one_smul] at h'
    exact h'

theorem assertions_of_embedding [IsAlgClosed L] (S : SchFT k) (t : L →+* ℂ) (ℓ : Nat.Primes)
    (fixed : ∀ v, v ∈ groundSpan S L t ℓ ↔ ∀ σ : Gal(L/k), rhoTw S L ℓ σ v = v)
    (geom : potential S L ℓ = divisorSpan S L t ℓ)
    (integral : potentialZ S L ℓ = divisorSpanZ S L t ℓ) : Assertions S.π L ℓ := by
  let Y := bar S L
  refine ⟨⟨analyticRoots t ℓ⟩, fun z => ?_⟩
  obtain ⟨a, ha⟩ := changeRoots (analyticRoots t ℓ) z
  let u := a⁻¹
  let w := Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom u
  let c := fun M => u.val • c1Z Y t ℓ M
  have level (M : Y.X.Line) (n : ℕ) : c M n = kummer Y.π (z.z n) M := by
    rw [kummer_eq, ← ha, ← twist_sp, ← twist_pull, c1_twist]
    let r := (PadicInt.toZModPow (p := ℓ.val) n).toMonoidHom
    change (Units.map r a⁻¹).val • (c1Z Y t ℓ M n) =
      ((Units.map r a)⁻¹).val • (c1Z Y t ℓ M n)
    rw [map_inv]
  have rat : (fun M => (Et.tower Y.X ℓ 2).toRat (c M)) =
      fun M => w.val • c1Q Y t ℓ M := by
    funext M
    change (Et.tower Y.X ℓ 2).toRat (u.val • c1Z Y t ℓ M) =
      algebraMap ℤ_[ℓ] ℚ_[ℓ] u.val • (Et.tower Y.X ℓ 2).toRat (c1Z Y t ℓ M)
    rw [IsScalarTower.algebraMap_smul, map_smul]
  refine ⟨c, ⟨level, ?_⟩, fun d hd => funext fun M =>
    ATower.Lim.ext fun n => (hd.1 M n).trans (level M n).symm⟩
  have hact : conjugate S.π (L := L) = act S L := funext (conjugate_eq S)
  simp only [hact]
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · change _ ↔ v ∈ Submodule.span ℚ_[ℓ] (Set.range fun M : S.X.Line =>
      (Et.tower Y.X ℓ 2).toRat (c ((cart S L).hom.lineMap M)))
    simp only [congrFun rat]
    rw [span_units w (fun M : S.X.Line => c1Q Y t ℓ ((cart S L).hom.lineMap M))]
    exact (fixed v).symm
  · change _ ↔ v ∈ Submodule.span ℚ_[ℓ] (Set.range fun M => (Et.tower Y.X ℓ 2).toRat (c M))
    rw [rat, span_units w (c1Q Y t ℓ)]
    change v ∈ potential S L ℓ ↔ v ∈ divisorSpan S L t ℓ
    rw [geom]
  · change _ ↔ v ∈ Submodule.span ℤ_[ℓ] (Set.range fun M => u.val • c1Z Y t ℓ M)
    rw [span_units u (c1Z Y t ℓ)]
    change v ∈ potentialZ S L ℓ ↔ v ∈ divisorSpanZ S L t ℓ
    rw [integral]

variable [CharZero k] [Algebra.EssFiniteType ℚ k] (f : X ⟶ Sp k)
  (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] [Algebra.IsAlgebraic k L]
  (ℓ : Nat.Primes) [Smooth f]

/-- Tate for divisors, smooth projective case. -/
theorem projective [IsProjective f] : Assertions f L ℓ := by
  have := IsProjective.isProper f
  have : IsSFT f := (isSFT_iff f).mpr ⟨inferInstance, inferInstance, inferInstance⟩
  let S : SchFT k := ⟨X, f⟩
  have : Smooth S.π := ‹Smooth f›
  have : IsProjective S.π := ‹IsProjective f›
  obtain ⟨t⟩ := exists_complex_embedding (k := k) L
  exact assertions_of_embedding S t ℓ (arithmetic S L t ℓ) (geometric S L t ℓ)
    (geometric_integral S L t ℓ)

/-- Tate for divisors, smooth quasi-projective case. -/
theorem quasiProjective [IsQuasiProjective f] : Assertions f L ℓ := by
  have : IsSFT f := (isSFT_iff f).mpr ⟨IsQuasiProjective.isSeparated f,
    IsQuasiProjective.quasiCompact, IsQuasiProjective.locallyOfFiniteType f⟩
  let S : SchFT k := ⟨X, f⟩
  have : Smooth S.π := ‹Smooth f›
  have : IsQuasiProjective S.π := ‹IsQuasiProjective f›
  obtain ⟨t⟩ := exists_complex_embedding (k := k) L
  exact assertions_of_embedding S t ℓ (arithmetic_open S L t ℓ) (geometric_open S L t ℓ)
    (geometric_integral_open S L t ℓ)

end TateDivisors

module

public import Tate.Chern
public import Tate.Twist
public import Tate.Averaging
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Tate.FieldDescent
import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# Arithmetic descent of the span of divisor classes

We specialize the descent theorem over an arbitrary algebraic closure to
the number-field conventions, including the prescribed coordinates for
the Kummer system and the subgroup of GQ fixing the ground field.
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
  simpa only [FieldBase.c1Q_qbar] using
    FieldBase.c1Q_prod (algebraMap qbar ℂ) ℓ Y L

private theorem c1Q_qbar_fun (Y : SchFT qbar) :
    FieldBase.c1Q Y (algebraMap qbar ℂ) ℓ = c1Q Y ℓ :=
  funext (FieldBase.c1Q_qbar ℓ Y)

attribute [local instance] qbAlg

private theorem rhoTw_qbar (g : GK K) (v : Et.cohomQ (bar X).X ℓ 2) :
    FieldBase.rhoTw X qbar ℓ (GKEquiv K g) v = rhoTw X ℓ g v := by
  rw [rhoTw_apply]
  rfl

variable [IsQuasiProjective (bar X).π]

/-- Arithmetic descent of divisor classes over any number field. -/
theorem ground_iff (v : Et.cohomQ (bar X).X ℓ 2) :
    v ∈ groundSpan X ℓ ↔ v ∈ divisorSpan X ℓ ∧ ∀ g : GK K, rhoTw X ℓ g v = v := by
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have : IsQuasiProjective (FieldBase.bar X qbar).π := ‹IsQuasiProjective (bar X).π›
  have h := FieldBase.ground_iff X qbar (algebraMap qbar ℂ) ℓ v
  rw [FieldBase.groundSpan, FieldBase.divisorSpan, c1Q_qbar_fun] at h
  refine h.trans (and_congr_right' ?_)
  exact ⟨fun hv g => (rhoTw_qbar X ℓ g v).symm.trans (hv _),
    fun hv g => (rhoTw_qbar X ℓ ((GKEquiv K).symm g) v).trans (hv _)⟩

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
  have : Algebra.IsAlgebraic K qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have : IsQuasiProjective (FieldBase.bar X qbar).π := ‹IsQuasiProjective (bar X).π›
  have h := FieldBase.divisorSpan_le_potential X qbar (algebraMap qbar ℂ) ℓ
  rw [FieldBase.divisorSpan, c1Q_qbar_fun] at h
  intro v hv
  have hv' : (Set.range fun g => FieldBase.rhoTw X qbar ℓ g v).Finite := h hv
  refine hv'.subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨GKEquiv K g, rhoTw_qbar X ℓ g v⟩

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

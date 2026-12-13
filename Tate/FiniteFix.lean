module

public import Tate.FieldOrbits
public import Tate.IntegralOrbit
public import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Tate classes over finite extensions

Under the finite-orbit equality, each Tate vector is fixed over a finite
extension. We first find an open stabilizer for each integral Kummer
class by descending two projective maps. A finite linear combination is
fixed on the intersection of the corresponding neighborhoods of one.
The converse uses the finite set of embeddings of a finite extension.
No implication from finite index to openness is needed.
-/

public section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Filter
open scoped Topology

variable {k : Type} [Field k]

section Linear

variable {L : Type} [Field L] [Algebra k L]
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ρ : Representation R (Gal(L/k)) V)

private theorem finite_orbit_of_finite_fix (v : V)
    (h : ∃ E : IntermediateField k L, FiniteDimensional k E ∧
      ∀ σ ∈ E.fixingSubgroup, ρ σ v = v) :
    (Set.range fun σ => ρ σ v).Finite := by
  obtain ⟨E, _, hE⟩ := h
  refine finite_range_of_restriction L _ E ?_
  intro σ τ e
  have hf : τ⁻¹ * σ ∈ E.fixingSubgroup := by
    refine (E.mem_fixingSubgroup_iff _).mpr ?_
    intro x hx
    have hxt : σ x = τ x := DFunLike.congr_fun e (⟨x, hx⟩ : E)
    change τ.symm (σ x) = x
    rw [hxt, τ.symm_apply_apply]
  change ρ σ v = ρ τ v
  rw [← mul_inv_cancel_left τ σ, map_mul, Module.End.mul_apply, hE _ hf]

/-- The Krull neighborhood basis at one describes openness of a stabilizer. -/
theorem isOpen_stabilizer_iff_exists_finite_fix (v : V) :
    IsOpen {σ : Gal(L/k) | ρ σ v = v} ↔
      ∃ E : IntermediateField k L, FiniteDimensional k E ∧
        ∀ σ ∈ E.fixingSubgroup, ρ σ v = v := by
  let : MulAction (Gal(L/k)) V :=
    { smul σ x := ρ σ x
      one_smul x := by change ρ 1 x = x; rw [map_one]; rfl
      mul_smul σ τ x := by change ρ (σ * τ) x = ρ σ (ρ τ x); rw [map_mul]; rfl }
  let H := MulAction.stabilizer (Gal(L/k)) v
  have ho : IsOpen (H : Set (Gal(L/k))) ↔ (H : Set (Gal(L/k))) ∈ 𝓝 1 :=
    ⟨fun h => h.mem_nhds H.one_mem, H.isOpen_of_mem_nhds⟩
  exact ho.trans (krullTopology_mem_nhds_one_iff k L _)

private theorem eventually_fix_span {ι : Type*} (c : ι → V)
    (hc : ∀ i, ∀ᶠ σ in 𝓝 (1 : Gal(L/k)), ρ σ (c i) = c i)
    {v : V} (hv : v ∈ Submodule.span R (Set.range c)) :
    ∀ᶠ σ in 𝓝 (1 : Gal(L/k)), ρ σ v = v := by
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact hc i
  | zero => exact Eventually.of_forall fun σ => map_zero _
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with σ hxσ hyσ
    rw [map_add, hxσ, hyσ]
  | smul a x _ hx =>
    filter_upwards [hx] with σ hσ
    rw [map_smul, hσ]

end Linear

variable (X : SchFT k) (L : Type) [Field L] [Algebra k L]
    [IsAlgClosed L] [Algebra.IsAlgebraic k L] (t : L →+* ℂ) (ℓ : Nat.Primes)
    [IsQuasiProjective (bar X L).π]

/-- Integral Kummer classes are fixed in a Krull neighborhood of one. -/
theorem eventually_fix_c1Z (M : (bar X L).X.Line) :
    ∀ᶠ σ in 𝓝 (1 : Gal(L/k)), rhoTwZ X L ℓ σ (c1Z (bar X L) t ℓ M) =
      c1Z (bar X L) t ℓ M := by
  have very {N : (bar X L).X.Line} (hN : N.IsVeryAmple (bar X L).π) :
      ∀ᶠ σ in 𝓝 (1 : Gal(L/k)), rhoTwZ X L ℓ σ (c1Z (bar X L) t ℓ N) =
        c1Z (bar X L) t ℓ N := by
    obtain ⟨ι, _, f, _, e⟩ := hN
    rw [← c1Z_eq _ _ _ e]
    obtain ⟨E, _, fac⟩ := exists_projective_factor X L f
    filter_upwards [E.fixingSubgroup_isOpen.mem_nhds E.fixingSubgroup.one_mem] with σ hσ
    have hf := fac σ 1 (AlgHom.ext fun x => (E.mem_fixingSubgroup_iff σ).mp hσ x x.prop)
    rw [act_one, Category.id_comp] at hf
    rw [rhoTwZ_c1Z, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hf]
  obtain ⟨H, hH⟩ := IsQuasiProjective.exists_isAmple (bar X L).π
  obtain ⟨n, h₁, h₂⟩ := ((hH.eventually_isVeryAmple_mul M (bar X L).π).and
    (hH.eventually_isVeryAmple (bar X L).π)).exists
  filter_upwards [very h₁, very h₂] with σ hprod hpow
  rw [c1Z_mul, map_add, hpow] at hprod
  exact add_left_cancel hprod

/-- Under integral geometric Tate, finite orbit is equivalent to being
fixed over a finite extension, including on torsion classes. -/
theorem mem_potentialZ_iff_exists_finite_fix
    (h : potentialZ X L ℓ = divisorSpanZ X L t ℓ) (v : Et.cohomZ (bar X L).X ℓ 2) :
    v ∈ potentialZ X L ℓ ↔
      ∃ E : IntermediateField k L, FiniteDimensional k E ∧
        ∀ σ ∈ E.fixingSubgroup, rhoTwZ X L ℓ σ v = v := by
  refine ⟨fun hv => ?_, finite_orbit_of_finite_fix _ _⟩
  exact (krullTopology_mem_nhds_one_iff k L {σ | rhoTwZ X L ℓ σ v = v}).mp
    (eventually_fix_span _ _ (eventually_fix_c1Z X L t ℓ) (h.le hv))

/-- Under rational geometric Tate, finite orbit is equivalent to being
fixed over a finite extension. -/
theorem mem_potential_iff_exists_finite_fix
    (h : potential X L ℓ = divisorSpan X L t ℓ) (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ potential X L ℓ ↔
      ∃ E : IntermediateField k L, FiniteDimensional k E ∧
        ∀ σ ∈ E.fixingSubgroup, rhoTw X L ℓ σ v = v := by
  refine ⟨fun hv => ?_, finite_orbit_of_finite_fix _ _⟩
  apply (krullTopology_mem_nhds_one_iff k L {σ | rhoTw X L ℓ σ v = v}).mp
  refine eventually_fix_span (rhoTw X L ℓ) (c1Q (bar X L) t ℓ) ?_ (h.le hv)
  intro M
  filter_upwards [eventually_fix_c1Z X L t ℓ M] with σ hσ
  rw [c1Q, ← toRat_rhoTwZ, hσ]

theorem mem_potentialZ_iff_isOpen_stabilizer
    (h : potentialZ X L ℓ = divisorSpanZ X L t ℓ) (v : Et.cohomZ (bar X L).X ℓ 2) :
    v ∈ potentialZ X L ℓ ↔ IsOpen {σ : Gal(L/k) | rhoTwZ X L ℓ σ v = v} :=
  (mem_potentialZ_iff_exists_finite_fix X L t ℓ h v).trans
    (isOpen_stabilizer_iff_exists_finite_fix _ _).symm

theorem mem_potential_iff_isOpen_stabilizer
    (h : potential X L ℓ = divisorSpan X L t ℓ) (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ potential X L ℓ ↔ IsOpen {σ : Gal(L/k) | rhoTw X L ℓ σ v = v} :=
  (mem_potential_iff_exists_finite_fix X L t ℓ h v).trans
    (isOpen_stabilizer_iff_exists_finite_fix _ _).symm

end Tate.FieldBase

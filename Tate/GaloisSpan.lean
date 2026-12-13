module

public import Tate.InvariantSpan

/-!
# Finite Galois orbits with arbitrary ℓ-adic coefficients

The comparison theorem tests rational Hodge vectors one at a time. To handle
arbitrary ℓ-adic vectors we use the stabilizer test over ℂ and the rational
descent of the entire invariant space of a realization system.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate Arith.Local

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {M : MHS n}

/-- The finite-orbit vectors in a realization satisfying comparison form
the ℓ-adic span of its rational Hodge vectors. -/
theorem Comparison.finite_orbit_iff_hodge_span (h : X.Comparison)
    (hm : X.HasMHS RI.hod M) (ℓ : Nat.Primes) (v : n → ℚ_[ℓ]) :
    (Set.range fun σ => (X.rhoAdic ℓ σ).val *ᵥ v).Finite ↔
      v ∈ Submodule.span ℚ_[ℓ] (vecMap (algebraMap ℚ ℚ_[ℓ]) ''
        {w | M.IsHodge (vecMap (algebraMap ℚ ℂ) w)}) := by
  have hρ (σ) : (X.rhoAdic ℓ σ).val.map (stdEmb ℓ) = (X.rho ℓ σ).val :=
    congrArg Units.val (h.etale.map_rhoAdic ℓ σ)
  rw [← Set.finite_image_iff (vecMap_injective (stdEmb ℓ)).injOn, ← Set.range_comp,
    hm.mem_hodge_span_iff]
  simp only [Function.comp_def, vecMap_mulVec, hρ]
  exact (h.mt_le_stabilizer_iff ℓ (vecMap (stdEmb ℓ) v) (zClosed_stabilizer_vec _)).symm

end OAI.NumberTheory.Transcendence.Groups.RSys

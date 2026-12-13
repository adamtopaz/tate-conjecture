module

public import Tate.InvariantSpan
public import Tate.Generated

/-!
# One-sided specialization for a finite orbit

The special embedding can have smaller Mumford–Tate group than the connected
monodromy group. The inclusion supplied at every embedding is enough to put
the finite-orbit vectors in the span of rational Hodge vectors.
-/

public section
noncomputable section

namespace Tate

open Matrix OAI.NumberTheory.Transcendence
open Groups MumfordTate MumfordTate.Spec Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]

/-- The connected algebraic monodromy group fixes each finite-orbit vector. -/
theorem connected_le_stabilizer {Γ : Type*} [Group Γ]
    (ρ : Γ →* GL n ℂ) (x : n → ℂ) (hx : (Set.range fun g => ρ g • x).Finite) :
    zIdentityComponent (zSubgroupClosure ρ.range) ≤ MulAction.stabilizer (GL n ℂ) x := by
  have hz := zClosed_stabilizer_vec x
  have hi : ((MulAction.stabilizer (GL n ℂ) x).comap ρ).index ≠ 0 := by
    let := MulAction.compHom (n → ℂ) ρ
    change (MulAction.stabilizer Γ x).index ≠ 0
    rw [MulAction.index_stabilizer]
    exact ((Set.ncard_pos hx).mpr (Set.range_nonempty _)).ne'
  rw [Subgroup.index_comap, hz.relIndex_ne_zero_iff] at hi
  rw [zIdentityComponent_zSubgroupClosure, zSubgroupClosure_le_iff hz]
  exact hi

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosure k L]
  {s : k →+* ℂ} {t : L →+* ℂ} {Z : Lens s n} {M : MHS n}

/-- The coordinates may be arbitrary ℓ-adic numbers. Only the generators
of the resulting subspace are required to come from rational Betti vectors. -/
theorem lens_mem_hodge_span (h : Readable Z) (hc : Contained Z) (hm : Z.HasMHS LI.hod M)
    (ht : t.comp (algebraMap k L) = s) (res : GalAt s →* Gal(L/k))
    (he : ∀ σ x, σ.val (t x) = t (res σ x)) (ℓ : Nat.Primes)
    (A : Gal(L/k) → Matrix n n ℚ_[ℓ])
    (hA : ∀ σ, (Z.T (.et ℓ σ)).val = (A (res σ)).map (stdEmb ℓ))
    (v : n → ℚ_[ℓ]) (hv : (Set.range fun τ => A τ *ᵥ v).Finite) :
    v ∈ Submodule.span ℚ_[ℓ] (vecMap (algebraMap ℚ ℚ_[ℓ]) ''
      {w | M.IsHodge (vecMap (algebraMap ℚ ℂ) w)}) := by
  obtain ⟨ρ, hρ, -⟩ := h ℓ L t ht
  let π : GalAt s →* GL n ℂ := (GeneralLinearGroup.map (stdEmb ℓ)).comp (ρ.comp res)
  have hπ : ∀ σ, Z.T (.et ℓ σ) = π σ := fun σ => hρ σ _ (he σ)
  have hmono : Mono Z ℓ = zSubgroupClosure π.range := by
    unfold Mono
    simp_rw [hπ]
    rfl
  rw [hm.mem_hodge_span_iff]
  refine (hc ℓ).trans ?_
  rw [hmono]
  apply connected_le_stabilizer
  refine (hv.image (vecMap (stdEmb ℓ))).subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨_, Set.mem_range_self (res σ), ?_⟩
  change vecMap (stdEmb ℓ) (A (res σ) *ᵥ v) = (π σ).val *ᵥ vecMap (stdEmb ℓ) v
  rw [vecMap_mulVec, ← hπ, hA]

end Tate

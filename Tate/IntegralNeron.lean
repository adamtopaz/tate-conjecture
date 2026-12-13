module

public import Tate.Neron

/-!
# Integral geometric divisor cycle maps

Artin comparison identifies integral Betti cohomology tensored with ℤℓ
with the ℓ-adic tower, compatibly with rationalization. We check Kummer
classes directly before imposing any hypothesis on Picard kernels.

Flatness over ℤ preserves the injection on Pic modulo its maximal
divisible subgroup, and hence on NS for smooth projective schemes.
The range assertions here concern the ℤℓ-span of divisor classes.
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Cell Deep PeriodRelations.Picard
open scoped TensorProduct

section Picard

variable {L : Type} [Field L] [IsAlgClosed L] (Y : SchFT L)
  (t : L →+* ℂ) (ℓ : Nat.Primes) [ArtinKit]

attribute [local implicit_reducible] SFT.forget

/-- Integral Artin comparison, including torsion in integral cohomology. -/
def integralBettiEtZ :
    ℤ_[ℓ] ⊗[ℤ] Betti.cohom ℤ (Y.pt (Sp.pt t)) 2 ≃ₗ[ℤ_[ℓ]] Et.cohomZ Y.X ℓ 2 :=
  (IsBaseChange.comp_equiv (singleB (Sp.pt t) ℤ 2 Y).symm _
    ((single Y).isBaseChange_BETZ (Sp.pt t) ℓ 2)).equiv.trans
    (singleETZX (SFT.forget _) ℓ 2 Y)

theorem integralBettiEtZ_tmul (a : ℤ_[ℓ]) (x : Betti.cohom ℤ (Y.pt (Sp.pt t)) 2) :
    integralBettiEtZ Y t ℓ (a ⊗ₜ[ℤ] x) =
      a • singleETZX (SFT.forget _) ℓ 2 Y
        ((single Y).BETZ (Sp.pt t) ℓ 2 ((singleB (Sp.pt t) ℤ 2 Y).symm x)) :=
  map_smul (singleETZX (SFT.forget _) ℓ 2 Y) a _

/-- Comparison commutes with rationalization on arbitrary tensors. -/
theorem toRat_integralBettiEtZ (x : ℤ_[ℓ] ⊗[ℤ] Betti.cohom ℤ (Y.pt (Sp.pt t)) 2) :
    (Et.tower Y.X ℓ 2).toRat (integralBettiEtZ Y t ℓ x) =
      integralBettiEt Y t ℓ
        (((algebraMap ℤ_[ℓ] ℚ_[ℓ]).toAddMonoidHom.toIntLinearMap.rTensor _) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    change _ = integralBettiEt Y t ℓ (algebraMap ℤ_[ℓ] ℚ_[ℓ] a ⊗ₜ[ℤ] y)
    rw [integralBettiEtZ_tmul, integralBettiEt_tmul, map_smul, IsScalarTower.algebraMap_smul,
      BET_castB, singleETX_apply, ATower.Hom.rat_toRat, ← singleETZX_apply]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The integral Betti first Chern class realizes the Kummer tower. -/
theorem integralBettiEtZ_c1 [Betti.AnRegular] (M : Y.X.Line) :
    integralBettiEtZ Y t ℓ (1 ⊗ₜ[ℤ] Y.c1 (Sp.pt t) M) = c1Z Y t ℓ M := by
  rw [integralBettiEtZ_tmul, one_smul, single_BETZ_c1]

variable [ChernLaws] [Kernels]

/-- The integral ℓ-adic realization of Pic modulo the maximal divisible subgroup. -/
def picQCycleZ : ℤ_[ℓ] ⊗[ℤ] PicQ Y →ₗ[ℤ_[ℓ]] Et.cohomZ Y.X ℓ 2 :=
  (integralBettiEtZ Y t ℓ).toLinearMap.comp
    ((cQHom Y (Sp.pt t)).toIntLinearMap.baseChange ℤ_[ℓ])

theorem picQCycleZ_injective : Function.Injective (picQCycleZ Y t ℓ) := by
  refine (integralBettiEtZ Y t ℓ).injective.comp ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (M := ℤ_[ℓ]) (cQHom Y (Sp.pt t)).toIntLinearMap (cQ_injective Y (Sp.pt t))

variable [Betti.AnRegular]

theorem picQCycleZ_clQ (a : ℤ_[ℓ]) (M : Y.X.Line) :
    picQCycleZ Y t ℓ (a ⊗ₜ[ℤ] clQ Y M) = a • c1Z Y t ℓ M := by
  rw [picQCycleZ, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  change integralBettiEtZ Y t ℓ (a ⊗ₜ[ℤ] cQ Y (Sp.pt t) (clQ Y M)) = _
  rw [cQ_cl, integralBettiEtZ_tmul, single_BETZ_c1]

theorem range_picQCycleZ :
    LinearMap.range (picQCycleZ Y t ℓ) = Submodule.span ℤ_[ℓ] (Set.range (c1Z Y t ℓ)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      obtain ⟨M, rfl⟩ := clQ_surjective Y y
      rw [picQCycleZ_clQ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self M))
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, rfl⟩
    exact ⟨_, (picQCycleZ_clQ Y t ℓ 1 M).trans (one_smul _ _)⟩

end Picard

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  [Smooth X.π] [IsProjective X.π] [Kernels]

/-- Algebraic equivalence on the smooth projective geometric fiber gives
the same quotient of Pic as division by its maximal divisible subgroup. -/
def nsToPicQZ :
    ℤ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] ⊗[ℤ] PicQ (bar X L) := by
  have : Smooth (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  exact LinearEquiv.baseChange ℤ ℤ_[ℓ] _ _ (nsEquiv (bar X L) (Sp.pt t)).toIntLinearEquiv

theorem nsToPicQZ_clNS (a : ℤ_[ℓ]) (M : (bar X L).X.Line) :
    nsToPicQZ X L t ℓ (a ⊗ₜ[ℤ] clNS (bar X L) M) = a ⊗ₜ[ℤ] clQ (bar X L) M := rfl

variable [ArtinKit] [ChernLaws]

/-- The integral geometric divisor cycle map in the Tate coordinates given by t. -/
def nsCycleZ : ℤ_[ℓ] ⊗[ℤ] NS (bar X L) →ₗ[ℤ_[ℓ]] Et.cohomZ (bar X L).X ℓ 2 :=
  (picQCycleZ (bar X L) t ℓ).comp (nsToPicQZ X L t ℓ).toLinearMap

theorem nsCycleZ_injective : Function.Injective (nsCycleZ X L t ℓ) :=
  (picQCycleZ_injective (bar X L) t ℓ).comp (nsToPicQZ X L t ℓ).injective

variable [Betti.AnRegular]

theorem nsCycleZ_clNS (a : ℤ_[ℓ]) (M : (bar X L).X.Line) :
    nsCycleZ X L t ℓ (a ⊗ₜ[ℤ] clNS (bar X L) M) = a • c1Z (bar X L) t ℓ M := by
  rw [nsCycleZ, LinearMap.comp_apply, LinearEquiv.coe_coe, nsToPicQZ_clNS, picQCycleZ_clQ]

theorem range_nsCycleZ :
    LinearMap.range (nsCycleZ X L t ℓ) =
      Submodule.span ℤ_[ℓ] (Set.range (c1Z (bar X L) t ℓ)) := by
  rw [nsCycleZ, LinearEquiv.range_comp]
  exact range_picQCycleZ (bar X L) t ℓ

end Tate.FieldBase

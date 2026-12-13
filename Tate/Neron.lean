module

public import Tate.FieldTate
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.NeronSeveri

/-!
# The Néron–Severi realization of potential Tate classes

The integral Betti Chern class embeds the Picard group modulo its maximal
divisible subgroup. Tensoring over ℤ with the flat module ℚℓ preserves this
injection. Artin comparison then identifies its value on each line bundle
with the ℓ-adic Kummer class, in the coordinates chosen by the embedding.

For smooth projective schemes the maximal divisible subgroup is the group
of algebraically trivial line bundles. The geometric Tate theorem therefore
identifies the full scalar extension of the Néron–Severi group with the
finite-orbit subspace of H²(1).
-/

@[expose] public section
noncomputable section

namespace Tate.FieldBase

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open Arith.Local Cell PeriodRelations.Picard MumfordTate MumfordTate.Spec
open scoped TensorProduct

section Picard

variable {L : Type} [Field L] [IsAlgClosed L] (Y : SchFT L)
  (t : L →+* ℂ) (ℓ : Nat.Primes) [ArtinKit]

attribute [local implicit_reducible] SFT.forget

/-- Extension of scalars from integral Betti to rational ℓ-adic cohomology. -/
def integralBettiEt :
    ℚ_[ℓ] ⊗[ℤ] Betti.cohom ℤ (Y.pt (Sp.pt t)) 2 ≃ₗ[ℚ_[ℓ]] Et.cohomQ Y.X ℓ 2 :=
  (IsBaseChange.comp_equiv (singleB (Sp.pt t) ℤ 2 Y).symm _
    (((single Y).isBaseChange_castB (Sp.pt t) 2 ℤ ℚ).comp
      ((single Y).isBaseChange_BET (Sp.pt t) ℓ 2))).equiv.trans
    (singleETX (SFT.forget _) ℓ 2 Y)

theorem integralBettiEt_tmul (a : ℚ_[ℓ]) (x : Betti.cohom ℤ (Y.pt (Sp.pt t)) 2) :
    integralBettiEt Y t ℓ (a ⊗ₜ[ℤ] x) =
      a • singleETX (SFT.forget _) ℓ 2 Y
        ((single Y).BET (Sp.pt t) ℓ 2 ((single Y).castB (Sp.pt t) 2 ℤ ℚ
          ((singleB (Sp.pt t) ℤ 2 Y).symm x))) :=
  map_smul (singleETX (SFT.forget _) ℓ 2 Y) a _

variable [ChernLaws] [Kernels]

/-- The ℓ-adic realization of Pic modulo the maximal divisible subgroup. -/
def picQCycle : ℚ_[ℓ] ⊗[ℤ] PicQ Y →ₗ[ℚ_[ℓ]] Et.cohomQ Y.X ℓ 2 :=
  (integralBettiEt Y t ℓ).toLinearMap.comp
    ((cQHom Y (Sp.pt t)).toIntLinearMap.baseChange ℚ_[ℓ])

theorem picQCycle_injective : Function.Injective (picQCycle Y t ℓ) := by
  refine (integralBettiEt Y t ℓ).injective.comp ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (M := ℚ_[ℓ]) (cQHom Y (Sp.pt t)).toIntLinearMap (cQ_injective Y (Sp.pt t))

variable [Betti.AnRegular]

theorem picQCycle_clQ (a : ℚ_[ℓ]) (M : Y.X.Line) :
    picQCycle Y t ℓ (a ⊗ₜ[ℤ] clQ Y M) = a • c1Q Y t ℓ M := by
  rw [picQCycle, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  change integralBettiEt Y t ℓ (a ⊗ₜ[ℤ] cQ Y (Sp.pt t) (clQ Y M)) = _
  rw [cQ_cl, integralBettiEt_tmul, single_BET_c1]

theorem range_picQCycle :
    LinearMap.range (picQCycle Y t ℓ) = Submodule.span ℚ_[ℓ] (Set.range (c1Q Y t ℓ)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      obtain ⟨M, rfl⟩ := clQ_surjective Y y
      rw [picQCycle_clQ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self M))
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, rfl⟩
    exact ⟨_, (picQCycle_clQ Y t ℓ 1 M).trans (one_smul _ _)⟩

end Picard

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  [IsAlgClosed L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  [Smooth X.π] [IsProjective X.π] [Kernels]

/-- Algebraic equivalence on the smooth projective geometric fiber gives
the same quotient of Pic as division by its maximal divisible subgroup. -/
def nsToPicQ :
    ℚ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ] PicQ (bar X L) := by
  have : Smooth (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  exact LinearEquiv.baseChange ℤ ℚ_[ℓ] _ _ (nsEquiv (bar X L) (Sp.pt t)).toIntLinearEquiv

theorem nsToPicQ_clNS (a : ℚ_[ℓ]) (M : (bar X L).X.Line) :
    nsToPicQ X L t ℓ (a ⊗ₜ[ℤ] clNS (bar X L) M) = a ⊗ₜ[ℤ] clQ (bar X L) M := rfl

variable [ArtinKit] [ChernLaws]

/-- The geometric divisor cycle map in coordinates on the Tate line given by t. -/
def nsCycle : ℚ_[ℓ] ⊗[ℤ] NS (bar X L) →ₗ[ℚ_[ℓ]] Et.cohomQ (bar X L).X ℓ 2 :=
  (picQCycle (bar X L) t ℓ).comp (nsToPicQ X L t ℓ).toLinearMap

theorem nsCycle_injective : Function.Injective (nsCycle X L t ℓ) :=
  (picQCycle_injective (bar X L) t ℓ).comp (nsToPicQ X L t ℓ).injective

variable [Betti.AnRegular]

theorem nsCycle_clNS (a : ℚ_[ℓ]) (M : (bar X L).X.Line) :
    nsCycle X L t ℓ (a ⊗ₜ[ℤ] clNS (bar X L) M) = a • c1Q (bar X L) t ℓ M := by
  rw [nsCycle, LinearMap.comp_apply, LinearEquiv.coe_coe, nsToPicQ_clNS, picQCycle_clQ]

theorem range_nsCycle :
    LinearMap.range (nsCycle X L t ℓ) = divisorSpan X L t ℓ := by
  rw [nsCycle, LinearEquiv.range_comp]
  exact range_picQCycle (bar X L) t ℓ

variable [CharZero k] [Algebra.EssFiniteType ℚ k] [Algebra.IsAlgebraic k L]
  [ArchTateTheory] [EtTate] [Geo.HodgeComparison] [Analytic.Connectivity] [Algebraization]

/-- For finitely generated k of characteristic zero, the geometric cycle
map identifies NS tensored with ℚℓ with the potential Tate classes. -/
def nsEquivPotential (sp : Specialization) :
    ℚ_[ℓ] ⊗[ℤ] NS (bar X L) ≃ₗ[ℚ_[ℓ]] potential X L ℓ :=
  (LinearEquiv.ofInjective _ (nsCycle_injective X L t ℓ)).trans
    (LinearEquiv.ofEq _ _
      ((range_nsCycle X L t ℓ).trans (geometric_of_specialization X L t ℓ sp).symm))

theorem nsEquivPotential_apply (sp : Specialization) (x : ℚ_[ℓ] ⊗[ℤ] NS (bar X L)) :
    (nsEquivPotential X L t ℓ sp x).val = nsCycle X L t ℓ x := rfl

theorem nsEquivPotential_clNS (sp : Specialization) (a : ℚ_[ℓ]) (M : (bar X L).X.Line) :
    (nsEquivPotential X L t ℓ sp (a ⊗ₜ[ℤ] clNS (bar X L) M)).val =
      a • c1Q (bar X L) t ℓ M :=
  nsCycle_clNS X L t ℓ a M

end Tate.FieldBase

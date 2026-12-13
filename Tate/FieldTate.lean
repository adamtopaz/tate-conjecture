module

public import Tate.FieldHodge
public import Tate.FieldDescent
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps

/-!
# The Tate conjecture for divisors from specialization in characteristic zero

The comparison hypotheses are explicit in this module. The only field
restriction is that k is finitely generated over ℚ. The embedding of its
algebraic closure into ℂ chooses coordinates on the Tate line. The two
conclusions hold for every such embedding and every prime.
-/

public section
noncomputable section

namespace Tate.FieldBase

open OAI.NumberTheory.Transcendence AlgebraicGeometry CategoryTheory
open Cell Deep MumfordTate MumfordTate.Spec

variable {k : Type} [Field k] (X : SchFT k) (L : Type) [Field L] [Algebra k L]
  (t : L →+* ℂ) (ℓ : Nat.Primes)

section Comparison

variable {s : k →+* ℂ} (ht : t.comp (algebraMap k L) = s)

/-- Complexifying and then pulling back agrees with pulling back and then
complexifying. The Hodge filtration is preserved by this pullback. -/
theorem bettiBase_mem_rationalF1 [Geo.Comparison]
    {x : (single X).HB (Sp.pt s) ℚ 2} (hx : x ∈ rationalF1 X s) :
    bettiBase X L t ht ℚ 2 x ∈ rationalF1 (bar X L) t := by
  rw [mem_rationalF1_iff] at hx ⊢
  erw [bettiBase_apply, ← coeffB_algebraMap, Along.coeffB_pullB, coeffB_algebraMap]
  exact Along.pullB_mem_F ht (Along.singleCart (cart X L)) hx

variable [IsAlgClosed L] [Smooth X.π] [IsProjective X.π] [Geo.HodgeComparison]
  [ArtinKit] [Betti.AnRegular] [PeriodRelations.Picard.ChernLaws]
  [Analytic.Connectivity] [PeriodRelations.Picard.Algebraization]

/-- Every rational Hodge generator maps into the ℓ-adic span of geometric
line-bundle classes. A nonzero integral multiple is a single Chern class. -/
theorem etLift_mem_divisorSpan {x : (single X).HB (Sp.pt s) ℚ 2}
    (hx : x ∈ rationalF1 X s) : etLift X L t ℓ ht x ∈ divisorSpan X L t ℓ := by
  have : Smooth (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  obtain ⟨d, hd, M, hM⟩ :=
    exists_zsmul_eq_bettiC1 (bar X L) t _ (bettiBase_mem_rationalF1 X L t ht hx)
  apply (Submodule.smul_mem_iff _ (Int.cast_ne_zero.mpr hd : (d : ℚ_[ℓ]) ≠ 0)).mp
  erw [Int.cast_smul_eq_zsmul, etLift_apply, ← map_zsmul, ← map_zsmul,
    hM, bettiC1_eq_castB, single_BET_c1]
  exact Submodule.subset_span (Set.mem_range_self M)

end Comparison

variable [CharZero k] [Algebra.EssFiniteType ℚ k] [IsAlgClosed L] [Algebra.IsAlgebraic k L]
    [Smooth X.π] [IsProjective X.π]

include k in
/-- An embedding for the geometric fiber exists for every base field covered
by specialization and every algebraic closure. -/
theorem exists_embedding (sp : Specialization) : Nonempty (L →+* ℂ) := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  have a := sp.assertions k
  obtain ⟨r, x, hx⟩ := a.manyEmbeddings.tbasis
  obtain ⟨s, -⟩ := a.manyEmbeddings.exists_embedding r x hx ∅ Set.countable_empty (by simp)
  obtain ⟨t, -⟩ := (a.restriction s L).1
  exact ⟨t⟩

variable [ArchTateTheory] [EtTate] [Geo.HodgeComparison] [ArtinKit]
  [Betti.AnRegular] [PeriodRelations.Picard.ChernLaws] [Analytic.Connectivity]
  [PeriodRelations.Picard.Algebraization]

/-- Geometric Tate for divisors over a finitely generated field of
characteristic zero, given the specialization and geometric inputs. -/
theorem geometric_of_specialization (sp : Specialization) :
    potential X L ℓ = divisorSpan X L t ℓ := by
  have : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have := IsProjective.isQuasiProjective (bar X L).π
  have := sp.frames
  refine le_antisymm ?_ (divisorSpan_le_potential X L t ℓ)
  intro v hv
  have h := finite_mem_hodge_span X L t ℓ rfl (sp.assertions k) v hv
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨x, hx, rfl⟩
  exact etLift_mem_divisorSpan X L t ℓ rfl hx

/-- Arithmetic Tate for divisors over the ground field with the same inputs. -/
theorem arithmetic_of_specialization (sp : Specialization)
    (v : Et.cohomQ (bar X L).X ℓ 2) :
    v ∈ groundSpan X L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw X L ℓ τ v = v := by
  have : IsProjective (bar X L).π := MorphismProperty.of_isPullback (cart X L).pb inferInstance
  have := IsProjective.isQuasiProjective (bar X L).π
  exact arithmetic_of_potential X L t ℓ (geometric_of_specialization X L t ℓ sp).le v

end Tate.FieldBase

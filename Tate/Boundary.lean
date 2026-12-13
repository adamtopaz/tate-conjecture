module

public import Tate.Annihilator
public import Tate.Cube
public import Tate.Dimension
public import Tate.GaugeOrbit
public import Tate.OpenTate

/-!
# Tate for divisors on smooth quasi-projective schemes in characteristic zero

A finite-index stabilizer fixes the normalized degree-two class. Its duality
functional on compactly supported cohomology is invariant for the complementary
twist. On a pure compactification the boundary kernel has only strictly negative
weights, so this functional vanishes on it. We descend the resulting image
condition to the ℓ-adic fiber and invoke the projective case.
-/

public section
noncomputable section

namespace Tate.FieldBase

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry
open Cell Betti MumfordTate MumfordTate.Spec

variable {k : Type} [Field k] [CharZero k]
    [ArchTateTheory] [ArtinKit] [Geo.Mixed] [EtTate]
    [AnRegular] [Poincare] [KunB] [Cube.BettiPair]

section Gauge

variable [Frames.Existence] (s : k →+* ℂ) (ℓ : Nat.Primes)
  (H : Subgroup (GalAt s)) [H.FiniteIndex]

/-- A normalized fixed class on the interior lifts to its smooth projective
compactification, provided that the compactification is equidimensional. -/
theorem liftsFixed_snc (A : Assertions k) (B : SNC k) (d : ℕ)
    (dx : ∀ z, B.bar.π.rdim z = d) :
    LiftsFixed s 2 (fun σ : H => etGaugeAt s ℓ σ.val)
      (fun σ => (etGaugeAt s ℓ σ.val).chi⁻¹) B.j := by
  intro x hx
  let a := (d : ℤ) - 1
  let n := 2 * a
  have e : 2 + n = 2 * (d : ℤ) := by unfold n a; omega
  have p := pdPair_snc B dx
  apply (mem_range_pullB_iff_dualPairB s p dx e x).mpr
  exact vanish_on_kernel_snc s ℓ H B n a rfl A
    (dualPairB (Sp.pt s) ℂ _ B.j d e x)
    (fun σ => dualPairB_twist_fixed (etGaugeAt s ℓ σ.val) p e (hx σ))

end Gauge

variable [Resolution] [Algebra.EssFiniteType ℚ k]
    {U X : SchFT k} (L : Type) [Field L] [Algebra k L]
    [IsAlgClosed L] [Algebra.IsAlgebraic k L] (t : L →+* ℂ) (ℓ : Nat.Primes)

/-- Removing a closed subset from a smooth quasi-projective scheme adds no
potential Tate class outside the image of restriction in degree two. -/
theorem potential_le_range_of_specialization [Smooth X.π] [IsQuasiProjective X.π]
    (j : U ⟶ X) [IsOpenImmersion j.hom] (sp : Specialization) :
    potential U L ℓ ≤ LinearMap.range (pull j L ℓ) := by
  obtain ⟨t⟩ := exists_embedding (k := k) L sp
  let s := t.comp (algebraMap k L)
  have := sp.frames
  refine potential_le_range_of_gauge L t ℓ (s := s) rfl j ?_
  intro H hH
  exact liftsFixed_open s 2 (fun σ : H => etGaugeAt s ℓ σ.val)
    (fun σ => (etGaugeAt s ℓ σ.val).chi⁻¹)
    (liftsFixed_snc s ℓ H (sp.assertions k)) j

variable (U : SchFT k) [Smooth U.π] [IsQuasiProjective U.π]
    [PeriodRelations.Picard.ChernLaws] [Analytic.Connectivity]
    [PeriodRelations.Picard.Algebraization]

/-- Geometric Tate for divisors with the comparison and geometric inputs. -/
theorem geometric_open_of_specialization (sp : Specialization) :
    potential U L ℓ = divisorSpan U L t ℓ := by
  obtain ⟨B, rfl, -⟩ := SnPair.compactify U
  have := IsProjective.isQuasiProjective B.bar.π
  exact geometric_of_range B.j L t ℓ sp
    (potential_le_range_of_specialization L ℓ B.j sp)

/-- Arithmetic Tate for divisors with the same inputs. -/
theorem arithmetic_open_of_specialization (sp : Specialization)
    (v : Et.cohomQ (bar U L).X ℓ 2) :
    v ∈ groundSpan U L t ℓ ↔ ∀ τ : Gal(L/k), rhoTw U L ℓ τ v = v := by
  have : IsQuasiProjective (bar U L).π :=
    MorphismProperty.of_isPullback (cart U L).pb inferInstance
  exact arithmetic_of_potential U L t ℓ
    (geometric_open_of_specialization L t ℓ U sp).le v

end Tate.FieldBase

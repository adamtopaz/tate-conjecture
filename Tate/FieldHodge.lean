module

public import Tate.LensSpan
public import Tate.FieldAction
public import Tate.Lefschetz
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Along
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure

/-! # From finite Galois orbits to Hodge generators at an arbitrary embedding -/

public section
noncomputable section

namespace Tate.FieldBase

open OAI.NumberTheory.Transcendence AlgebraicGeometry Matrix
open Groups MumfordTate MumfordTate.Spec Arith.Local Cell Deep

variable {k : Type} [Field k] {s : k →+* ℂ} {X : SchFT k}
  {n : Type} [DecidableEq n] [Fintype n]

/-- A rational Hodge vector of the once-twisted system belongs to F¹ on
the original cohomology. Only this direction is needed. -/
theorem twist_hodge_mem [FrameMixed] (r : (single X).Frames s 2 n)
    {M : MHS n} (hm : (r.lens.tateTwist (tateLens s) 1).HasMHS LI.hod M)
    (x : (single X).HB (Sp.pt s) ℚ 2)
    (hx : M.IsHodge (vecMap (algebraMap ℚ ℂ) (r.b.equivFun x))) :
    x ∈ rationalF1 X s := by
  have h := hx.2.2
  rw [← hm.F_eq, (tateLens_action s).tateTwist_F, zero_add,
    (lens_hasMHS r).F_eq, r.mhs_F, r.mem_F] at h
  rw [mem_rationalF1_iff, ← r.B_repr]
  exact h

variable (X : SchFT k) (L : Type) [Field L] [Algebra k L] (t : L →+* ℂ) (ℓ : Nat.Primes)
  (ht : t.comp (algebraMap k L) = s)

omit [DecidableEq n] in
/-- Coordinate extension along an arbitrary basis obtained from Betti classes. -/
theorem equivFun_etLift (r : (single X).Frames s 2 n)
    (b : Module.Basis n ℚ_[ℓ] (Et.cohomQ (bar X L).X ℓ 2))
    (hb : ∀ j, b j = etLift X L t ℓ ht (r.b j))
    (x : (single X).HB (Sp.pt s) ℚ 2) :
    b.equivFun.symm (vecMap (algebraMap ℚ ℚ_[ℓ]) (r.b.equivFun x)) =
      etLift X L t ℓ ht x := by
  rw [Module.Basis.equivFun_symm_apply]
  simp_rw [hb]
  change (∑ j, algebraMap ℚ ℚ_[ℓ] (r.b.equivFun x j) • etLift X L t ℓ ht (r.b j)) = _
  simp_rw [← (etLift X L t ℓ ht).map_smulₛₗ]
  rw [← map_sum, r.b.sum_equivFun]

variable [CharZero k] [IsAlgClosure k L] [Smooth X.π] [IsProjective X.π]
    [ArchTateTheory] [ArtinKit] [Frames.Existence] [EtTate]

/-- At any embedding, specialization gives the hard inclusion. The reverse
inclusion will follow from the finite orbits of line-bundle classes. -/
theorem finite_mem_hodge_span (a : Assertions k)
    (v : Et.cohomQ (bar X L).X ℓ 2)
    (hv : (Set.range fun τ => rhoTw X L ℓ τ v).Finite) :
    v ∈ Submodule.span ℚ_[ℓ] (etLift X L t ℓ ht '' (rationalF1 X s : Set _)) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  obtain ⟨m, ⟨r⟩⟩ := Frames.Existence.fin (single X) s 2
  let Z := r.lens.tateTwist (tateLens s) 1
  have hz : Valid Z := a.valid s Z (generated_twist r 1)
  obtain ⟨M, hm⟩ := hz.mhs
  obtain ⟨res, -, he⟩ := (a.restriction s L).2 t ht
  obtain ⟨b, hb, hρ⟩ := exists_twisted_basis X L t ℓ ht r
  let A := fun τ => LinearMap.toMatrix b b (rhoTw X L ℓ τ)
  have hA : ∀ σ, (Z.T (.et ℓ σ)).val = (A (res σ)).map (stdEmb ℓ) := by
    intro σ
    unfold Z A
    rw [twist_et, zpow_one, hρ σ _ (he σ)]
  have hf : (Set.range fun τ => A τ *ᵥ b.equivFun v).Finite := by
    refine (hv.image b.equivFun).subset ?_
    rintro _ ⟨τ, rfl⟩
    exact ⟨_, Set.mem_range_self τ, (LinearMap.toMatrix_mulVec_repr b b _ _).symm⟩
  have h := lens_mem_hodge_span hz.reads hz.contained hm ht res he ℓ A hA (b.equivFun v) hf
  have him := Submodule.mem_map_of_mem (f := b.equivFun.symm.toLinearMap) h
  rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.map_span,
    Set.image_image] at him
  refine Submodule.span_mono ?_ him
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := r.b.equivFun.surjective y
  exact ⟨x, twist_hodge_mem r hm x hy, (equivFun_etLift X L t ℓ ht r b hb x).symm⟩

end Tate.FieldBase

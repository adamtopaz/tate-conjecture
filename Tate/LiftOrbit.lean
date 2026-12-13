module

public import OAI.NumberTheory.Transcendence.Groups.Representation.Basic

/-!
# Lifting vectors with finite orbit through equivariant maps

If the source of an equivariant linear map is semisimple, then every vector in its range
with a finite orbit is the image of a vector with a finite orbit. An equivariant projection
onto the kernel gives an equivariant section over the range. The lift therefore has the
same stabilizer as the given vector.
-/

public section

namespace Tate

open OAI.NumberTheory.Transcendence.Groups

/-- Vectors with finite orbit in the range of an equivariant map from a semisimple
representation lift to vectors with finite orbit. -/
theorem lift_finite_orbit {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (τ : Representation k G W)
    (f : V →ₗ[k] W) (he : ∀ g x, f (ρ g x) = τ g (f x))
    (hρ : ρ.IsSemisimpleRepresentation) (w : W) (hw : w ∈ LinearMap.range f)
    (hf : (Set.range fun g => τ g w).Finite) :
    ∃ v, f v = w ∧ (Set.range fun g => ρ g v).Finite := by
  classical
  have hP : RepStable ρ (LinearMap.ker f) := fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [he, hx, map_zero]
  obtain ⟨p, hp, hpe⟩ := hP.exists_proj hρ
  obtain ⟨u, rfl⟩ := hw
  refine ⟨u - p u, by rw [map_sub, LinearMap.mem_ker.mp (hp.map_mem u), sub_zero], ?_⟩
  -- The translates of `u - p u` depend only on the translates of `f u`.
  have key (g h : G) (e : τ g (f u) = τ h (f u)) : ρ g (u - p u) = ρ h (u - p u) := by
    have hk : ρ g u - ρ h u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, he, he, e, sub_self]
    have hid := hp.map_id _ hk
    rw [map_sub] at hid
    rw [map_sub, map_sub, ← hpe, ← hpe, sub_eq_sub_iff_sub_eq_sub]
    exact hid.symm
  let F : W → V := fun y => ρ (Classical.epsilon fun g => τ g (f u) = y) (u - p u)
  have hF (g : G) : ρ g (u - p u) = F (τ g (f u)) :=
    key _ _ (Classical.epsilon_spec (p := fun h => τ h (f u) = τ g (f u)) ⟨g, rfl⟩).symm
  refine (hf.image F).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, (hF g).symm⟩

end Tate

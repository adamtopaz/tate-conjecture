module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Tests
public import OAI.NumberTheory.Transcendence.Groups.Hodge.System
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-! # Rational Hodge span and stabilizers over an arbitrary coefficient prime -/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate Arith.Local

variable {K : IntermediateField ℚ ℂ} {I : Type*} {n : Type} [DecidableEq n] [Fintype n]
  {X : RSys K I n} {i : HT → I} {M : MHS n}

/-- A vector over ℚℓ belongs to the ℚℓ-span of rational Hodge classes
exactly when its image over ℂ is fixed by the Mumford–Tate group. -/
theorem HasMHS.mem_hodge_span_iff (hm : X.HasMHS i M) (ℓ : Nat.Primes) (v : n → ℚ_[ℓ]) :
    v ∈ Submodule.span ℚ_[ℓ] (vecMap (algebraMap ℚ ℚ_[ℓ]) ''
      {w | M.IsHodge (vecMap (algebraMap ℚ ℂ) w)}) ↔
    X.mt i ≤ MulAction.stabilizer (GL n ℂ) (vecMap (stdEmb ℓ) v) := by
  have hq (w : n → ℚ) :
      vecMap (stdEmb ℓ) (vecMap (algebraMap ℚ ℚ_[ℓ]) w) =
        vecMap (algebraMap ℚ ℂ) w := by
    rw [vecMap_vecMap, show (stdEmb ℓ).comp (algebraMap ℚ ℚ_[ℓ]) =
      algebraMap ℚ ℂ from Subsingleton.elim ..]
  have hs : vecMap (stdEmb ℓ) '' (vecMap (algebraMap ℚ ℚ_[ℓ]) ''
      {w | M.IsHodge (vecMap (algebraMap ℚ ℂ) w)}) = {w | M.sys.IsInvariant w} := by
    rw [Set.image_image]
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, hq, MHS.sys_isInvariant]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hw
      obtain ⟨a, rfl⟩ := isRationalPoint_vec_iff.mp hw.1
      exact ⟨a, hw, rfl⟩
  rw [← vecMap_mem_vecSpan_iff (stdEmb ℓ), vecSpan_span, hs, mem_span_isInvariant,
    MHS.sys_group, ← hm.mt_eq]
  rfl

end OAI.NumberTheory.Transcendence.Groups.RSys

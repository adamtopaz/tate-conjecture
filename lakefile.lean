import Lake
open Lake DSL

package tate where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
require OAI from git
  "https://github.com/openai/math.git" @ "0a7d702ba75db81ba09de7600adeefcd637588c1" / "lean"

@[default_target]
lean_lib Tate

-- Both files declare the same endpoints. Build them as separate modules.
lean_lib ComparatorChallenges where
  globs := #[`ComparatorChallenges.+]

import Lake
open Lake DSL
package tate where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
lean_lib OAI where
  srcDir := ".deps/lean"
@[default_target]
lean_lib Tate

-- Both files declare the same endpoints. Build them as separate modules.
lean_lib ComparatorChallenges where
  globs := #[`ComparatorChallenges.+]

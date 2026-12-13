module

import Tate
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Verify that the named results have only the standard Lean axiom dependencies. -/

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let results := [
    ``OAI.NumberTheory.Transcendence.Groups.RSys.Comparison.finite_orbit_iff_hodge_span,
    ``Tate.singleEquiv_twisted,
    ``Tate.singleEquiv_geomEtLift,
    ``Tate.c1Q_pull,
    ``Tate.single_BETZ_c1,
    ``Tate.single_BET_c1,
    ``Tate.exists_norm_line,
    ``Tate.finite_projective_orbit,
    ``Tate.ground_iff,
    ``Tate.divisorSpan_le_potential,
    ``Tate.arithmetic_of_potential]
  for n in results do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

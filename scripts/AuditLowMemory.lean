module

import OAI.NumberTheory.Transcendence.Geo.Katz.Fiber
import OAI.NumberTheory.Transcendence.Deep.Relative.ChartModel
import OAI.NumberTheory.Transcendence.Deep.Absolute.UnitComparison
import OAI.NumberTheory.Transcendence.Deep.Frob.RelayEval
import OAI.NumberTheory.Transcendence.Deep.Relative.Reflect
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
Audit declarations affected by the five optional patches. This script also
runs against the reference build. See patches/low-memory/README.md.
-/

open Lean OAI.NumberTheory.Transcendence

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``Katz.Fiber.period, ``Deep.Rel.ChartModel.wrapped,
      ``Deep.Rel.ChartModel.toBundle_apply, ``Deep.Period.logClass, ``Deep.Period.sn_matches,
      ``Deep.Period.logClass_deRham, ``Deep.Period.witness_unit,
      ``Deep.Crys.Relay.fromN_eq_open, ``Deep.Crys.Relay.Supplies.agrees,
      ``Deep.Rel.openClass_mapN, ``Deep.Rel.agrees, ``Deep.Rel.ticket,
      ``Deep.Rel.basin_reflects] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

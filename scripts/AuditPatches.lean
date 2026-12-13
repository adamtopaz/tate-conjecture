module

import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge
import OAI.NumberTheory.Transcendence.Deep.Artin.Cross
import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean OAI.NumberTheory.Transcendence

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``Geo.dRinc_unit, ``Cell.BETIsoZ_δB, ``Deep.Weave.pay_morph] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

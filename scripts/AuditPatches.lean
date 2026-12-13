module

import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge
import OAI.NumberTheory.Transcendence.Deep.Artin.Cross
import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt
import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction
import OAI.NumberTheory.Transcendence.Deep.Absolute.PPBatch
import OAI.NumberTheory.Transcendence.Deep.Absolute.ComparisonProof
import OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective
import OAI.NumberTheory.Transcendence.Deep.Frob.Op
import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean OAI.NumberTheory.Transcendence

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``Geo.dRinc_unit, ``Cell.BETIsoZ_δB, ``Deep.Weave.pay_morph,
      ``Deep.Period.snView, ``Deep.Period.trunc_preserves, ``Deep.Period.snTruncate_zero,
      ``Deep.Period.batch_morph, ``Deep.Period.witness_good, ``Deep.Period.map_of_tray,
      ``Deep.Period.openView,
      ``Deep.Period.openView_snJ, ``LogFam.hunit, ``LogFam.DMap.hcell_hunit,
      ``Geo.MixedLog.outcome] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"

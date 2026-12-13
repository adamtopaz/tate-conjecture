import Lean.Util.Path
import Lean.Environment
import Lean.Util.FoldConsts

/-!
# Trace the named inputs of the divisor proofs

Read the compiled types and values, including private instances. Follow
dependencies within this project up to the declarations supplied by the
two input modules. In --upstream mode follow the optional CheckUpstream
proofs up to the corresponding declarations in the OpenAI modules.

Other external references (e.g. individual geometry lemmas used by the
reductions) are outside this count. For a transitive axiom audit use Replay.
-/

open Lean

private def directNames : List (Name × Name) := [
  (`specialization, `MumfordTate.Spec.Specialization.assembled),
  (`archTate, `MumfordTate.ArchTateTheory.assembled),
  (`etTate, `MumfordTate.EtTate.assembled),
  (`hodge, `Geo.HodgeComparison.assembled),
  (`artin, `ArtinKit.assembled),
  (`regular, `Betti.AnRegular.assembled),
  (`chern, `PeriodRelations.Picard.ChernLaws.assembled),
  (`connectivity, `Analytic.Connectivity.assembled),
  (`algebraization, `PeriodRelations.Picard.Algebraization.holds),
  (`kernels, `PeriodRelations.Picard.Kernels.holds),
  (`mixed, `Geo.Mixed.assembled),
  (`resolution, `Resolution.assembled),
  (`poincare, `Betti.Poincare.assembled),
  (`kunB, `Cell.KunB.assembled),
  (`bettiPair, `Cube.BettiPair.assembled)]

private def upstream (n : Name) : Name :=
  `OAI.NumberTheory.Transcendence ++ n

private def inputs (env : Environment) (root : Name) (direct : Bool) : IO NameSet := do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No module for {n}"
    let m := env.header.moduleNames[i]!
    if m == `Tate.Geometry || m == `Tate.Specialization then
      if direct then throw <| IO.userError s!"Local assembly in direct proof via {n}"
      found := found.insert n
      continue
    unless (`Tate).isPrefixOf m || m == `scripts.CheckUpstream do
      if direct && directNames.any (fun p => upstream p.2 == n) then
        found := found.insert n
      continue
    let some ci := env.constants.map₁[n]? | throw <| IO.userError s!"Missing {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  return found

private def check (env : Environment) (direct : Bool) (roots expected : List Name) : IO Unit := do
  let names ← expected.mapM fun n => do
    unless direct do return `Tate.Inputs ++ n
    let some original := directNames.lookup n | throw <| IO.userError s!"No upstream name for {n}"
    return upstream original
  for root in roots do
    let actual ← inputs env root direct
    unless actual.toList.mergeSort Name.quickLt == names.mergeSort Name.quickLt do
      throw <| IO.userError s!"{root} reached {actual.toList}, expected {names}"
    IO.println s!"{root} ({names.length}) {expected}"

unsafe def main (args : List String) : IO Unit := do
  let direct ← match args with
    | [] => pure false
    | ["--upstream"] => pure true
    | _ => throw <| IO.userError "Usage: TraceInputs.lean [--upstream]"
  initSearchPath (← findSysroot)
  let mod := if direct then `scripts.CheckUpstream else `Tate.Divisors
  Lean.withImportModules #[{ module := mod }] {} fun env => do
    let check := check env direct
    let cmp := [`specialization, `archTate, `etTate, `artin, `regular]
    let pic := [`chern, `connectivity, `algebraization]
    let proj := cmp ++ [`hodge] ++ pic
    let boundary := cmp ++ [`mixed, `resolution, `poincare, `kunB, `bettiPair]
    let quasi := boundary ++ pic
    if direct then
      check [`CheckUpstream.embedding] [`specialization]
      check [`CheckUpstream.projective] (proj ++ [`kernels])
      check [`CheckUpstream.quasiProjective] (quasi ++ [`kernels])
      return
    let field (ns : List Name) := ns.map fun n => `Tate.FieldBase ++ n
    check (field [`exists_complex_embedding]) [`specialization]
    check (field [`geometric, `arithmetic, `geometric_integral]) proj
    check (field [`neronSeveri, `neronSeveri_integral]) (proj ++ [`kernels])
    check (field [`potential_le_range]) boundary
    check (field [`geometric_open, `arithmetic_open, `geometric_integral_open]) quasi
    check (field [`picard, `picard_integral]) (quasi ++ [`kernels])
    check [`Tate.geometric_numberField, `Tate.arithmetic_numberField]
      ([`theoremG, `artin, `regular, `mixed] ++ pic)

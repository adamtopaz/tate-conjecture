import Lean.Replay
import Lean.Util.Path

/-!
# Inspect the actual proof terms and replay them into an empty Lean kernel

Run with `lake env lean --run scripts/Replay.lean`. Passing `--audit-only`
walks the same terms and checks the axioms without replay. A module followed by
declaration names can be supplied instead of the default final results.

This separate executable imports no project modules at elaboration time.
Like Lean's leanchecker it reads all declaration bodies with extensions off.
Replay checks the proof artifacts again using the same Lean kernel.
-/

open Lean

private def targets : Array Name := #[
  `Tate.FieldBase.exists_complex_embedding,
  `Tate.FieldBase.geometric,
  `Tate.FieldBase.arithmetic,
  `Tate.FieldBase.geometric_integral,
  `Tate.FieldBase.neronSeveri,
  `Tate.FieldBase.neronSeveri_integral,
  `Tate.FieldBase.potential_le_range,
  `Tate.FieldBase.geometric_open,
  `Tate.FieldBase.arithmetic_open,
  `Tate.FieldBase.geometric_integral_open,
  `Tate.FieldBase.picard,
  `Tate.FieldBase.picard_integral,
  `Tate.geometric_numberField,
  `Tate.arithmetic_numberField,
  `Tate.FieldBase.galoisNS,
  `Tate.FieldBase.galoisNS_clNS,
  `Tate.FieldBase.galoisNSBase,
  `Tate.FieldBase.galoisNSBase_tmul,
  `Tate.FieldBase.cycleQ,
  `Tate.FieldBase.cycleZ,
  `Tate.FieldBase.cycleQ_clNS,
  `Tate.FieldBase.cycleZ_clNS,
  `Tate.FieldBase.cycleQ_equivariant,
  `Tate.FieldBase.cycleZ_equivariant,
  `Tate.FieldBase.cycleQ_exact,
  `Tate.FieldBase.cycleZ_exact,
  `Tate.FieldBase.fixedQ,
  `Tate.FieldBase.fixedQ_apply,
  `Tate.FieldBase.fixedZ,
  `Tate.FieldBase.fixedZ_apply,
  `Tate.FieldBase.finite_orbit_iff_finite_fix,
  `Tate.FieldBase.finite_orbit_iff_finite_fix_integral,
  `Tate.FieldBase.finite_orbit_iff_open,
  `Tate.FieldBase.finite_orbit_iff_open_integral]

/-- Traverse types and values, including proofs, opaque bodies and every
inductive in a mutual block. Do not consult the exported axiom summaries. -/
private def closure (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut found : Std.HashMap Name ConstantInfo := {}
  let mut axioms := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if found.contains n then continue
    let some ci := env.constants.map₁[n]?
      | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Cannot replay unsafe or partial declaration {n}"
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      axioms := axioms.push n
    | .inductInfo i => todo := todo ++ i.all.toArray
    -- The kernel installs the quotient primitives together, including Quot.lift.
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
    found := found.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      unless found.contains dep do todo := todo.push dep
  IO.println s!"Inspected {found.size} declarations for {roots.size} targets"
  IO.println s!"Axioms {axioms}"
  return found

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (flags, names) := args.partition (·.startsWith "-")
  for flag in flags do
    unless flag == "--audit-only" do throw <| IO.userError s!"Unknown flag {flag}"
  let (mod, roots) ← match names with
    | [] => pure (`Tate.Fixed, targets)
    | [m] => throw <| IO.userError s!"Expected at least one declaration in {m}"
    | m :: ns => pure (m.toName, (ns.map String.toName).toArray)
  Lean.withImportModules #[{ module := mod }] {} fun env => do
    let checked ← closure env roots
    unless flags.contains "--audit-only" do
      IO.println "Starting kernel replay"
      (← IO.getStdout).flush
      let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay checked
      for root in roots do
        unless (fresh.find? root).isSome do
          throw <| IO.userError s!"Missing result after replay {root}"
      IO.println "Kernel replay complete"

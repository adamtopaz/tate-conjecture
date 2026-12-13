import Lean

/-!
Compare the public .olean tables of modules from two trusted build directories.
Names, kinds, safety, level parameters and import tables must agree.
Check the exported types and transparent values as Lean expressions, allowing
metadata erasure, beta reduction and let substitution. Compare binder names
and annotations using `Expr.equal`, including after reduction. No named constants
are unfolded. A difference that persists after 64 steps fails the check.

This checks changes to declarations in the small-memory patches. It omits
private declarations, theorem proofs, opaque bodies and environment extensions.
Read only trusted artifacts here. Use Comparator to check a proposed solution.
-/

open Lean

private def step (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ x => some x
    | .letE _ _ v b _ => some (b.instantiate1 v)
    | .app (.lam _ _ body _) a => some (body.instantiate1 a)
    | _ => none

private def compareExpr (what : String) (a b : Expr) : IO Unit := do
  if a.equal b then return
  let mut l := a
  let mut r := b
  for _ in [:64] do
    let l' := step l
    let r' := step r
    if l'.equal r' then
      IO.println s!"  βζ {what}"
      return
    if l.equal l' && r.equal r' then break
    l := l'
    r := r'
  throw <| IO.userError s!"Difference in {what}"

private def kind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def checkModule (base candidate : System.FilePath) (name : String) : IO Unit := do
  IO.println s!"Comparing {name}"
  let path := name.replace "." "/" ++ ".olean"
  let (a, _) ← readModuleData (base / path)
  let (b, _) ← readModuleData (candidate / path)
  unless a.isModule && b.isModule && a.imports == b.imports do
    throw <| IO.userError "Module flags or imports changed"
  let ys := Std.HashMap.ofList (b.constants.toList.map fun c => (c.name, c))
  unless a.constNames == a.constants.map (·.name) && b.constNames == b.constants.map (·.name) do
    throw <| IO.userError "Inconsistent exported name table"
  let mut defs := 0
  for c in a.constants do
    let n := c.name
    let some d := ys[n]? | throw <| IO.userError s!"Missing declaration {n}"
    unless c.levelParams == d.levelParams && kind c == kind d &&
        c.isUnsafe == d.isUnsafe && c.isPartial == d.isPartial do
      throw <| IO.userError s!"Changed declaration header {n}"
    compareExpr s!"type of {n}" c.type d.type
    if let some v := c.value? then
      let some w := d.value? | throw <| IO.userError s!"Missing value {n}"
      defs := defs + 1
      compareExpr s!"body of {n}" v w
  for d in b.constants do
    unless a.constNames.contains d.name do
      throw <| IO.userError s!"Additional declaration {d.name}"
  IO.println s!"{a.constants.size} types and {defs} definition bodies agree"

def main (args : List String) : IO Unit := do
  let base :: candidate :: first :: rest := args
    | throw <| IO.userError "Expected two lib/lean paths and at least one module name"
  for name in first :: rest do checkModule base candidate name

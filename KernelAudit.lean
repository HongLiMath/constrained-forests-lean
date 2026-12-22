import Lean.AddDecl
import Lean.Util.Path

/-!
A second kernel check independent of the tactics and elaborators of the
project. Load saved terms as data and replay all theorem declarations
and their dependencies from the four entry points. With Lean 4.25.2,
run `python build.py` or set LEAN_PATH to the compiled modules and run
`lean -s 65536 --run KernelAudit.lean`.
-/
open Lean
namespace KernelAudit

def roots : Array Name :=
  #[`ConstrainedForest.theorem1, `ConstrainedForest.fractional, `ConstrainedForest.roundingAssertion,
    `ConstrainedForest.graphGuarantee]

def project (n : Name) : Bool := ![`Init, `Lean, `Std].contains n.getRoot

def inspect (src : Environment) (seeds : Array Name) : IO (Std.HashMap Name ConstantInfo) := do
  let names := src.header.moduleNames
  let mut todo := seeds
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut modules : NameSet := {}
  let mut theorems := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if selected.contains n then continue
    let some idx := src.getModuleIdxFor? n | throw <| IO.userError s!"No module for {n}"
    let m := names[idx.toNat]!
    if !project m then continue
    let some c := src.checked.get.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Uncheckable declaration {n}"
    match c with
    | .axiomInfo _ => throw <| IO.userError s!"Project axioms include {n}"
    | .inductInfo v =>
      todo := todo ++ v.ctors.toArray ++ v.all.toArray
    | .recInfo v => todo := todo ++ v.all.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .thmInfo _ => theorems := theorems + 1
    | _ => pure ()
    selected := selected.insert n c
    modules := modules.insert m
    for d in c.getUsedConstantsAsSet do
      todo := todo.push d
  IO.println s!"Proof dependencies: {selected.size} project declarations, {theorems} theorem declarations, {modules.toList.length} project modules."
  return selected

/-- Work on complete names in the kernel. Different modules can have
private auxiliary declarations with the same short name. -/
structure Step where
  decl : Declaration
  deps : NameSet

def step? (cs : Std.HashMap Name ConstantInfo) (c : ConstantInfo) : Option Step := Id.run do
  let deps := c.getUsedConstantsAsSet
  match c with
  | .defnInfo v => return some ⟨.defnDecl v, deps⟩
  | .thmInfo v => return some ⟨.thmDecl v, deps⟩
  | .opaqueInfo v => return some ⟨.opaqueDecl v, deps⟩
  | .inductInfo v =>
    if v.all.head? != some v.name then return none
    let mut used := deps
    let mut specs := #[]
    for n in v.all do
      let member := cs[n]!
      for k in member.getUsedConstantsAsSet do used := used.insert k
      let mut ctors := #[]
      for cn in member.inductiveVal!.ctors do
        let ctor := cs[cn]!
        for k in ctor.getUsedConstantsAsSet do used := used.insert k
        ctors := ctors.push (Constructor.mk cn ctor.type)
      specs := specs.push (InductiveType.mk n member.type ctors.toList)
    for n in v.all do
      used := used.erase n
      for cn in cs[n]!.inductiveVal!.ctors do used := used.erase cn
    return some ⟨.inductDecl v.levelParams v.numParams specs.toList false, used⟩
  | _ => return none

/-- Use the name-to-value map of the imported kernel environment.
Generated equation lemmas can occur in several modules, and their
retained values can reference private names from any of those modules.
Follow actual dependencies rather than relying on module order. -/
def submit (env : Kernel.Environment) (cs : Std.HashMap Name ConstantInfo) :
    IO Kernel.Environment := do
  let mut e := env
  let mut pending : NameSet := {}
  let mut count := 0
  let mut stack : List (Name × Option Step) := cs.keys.map fun n => (n,none)
  while !stack.isEmpty do
    let (n,action) :: rest := stack | break
    stack := rest
    if (e.find? n).isSome then continue
    let some c := cs[n]? | throw <| IO.userError s!"Missing dependency {n}"
    match action with
    | some s =>
      match e.addDeclCore 0 s.decl none with
      | .ok k => e := k
      | .error ex =>
        throw <| IO.userError s!"Kernel rejected {n}\n{← (ex.toMessageData {}).toString}"
      pending := pending.erase n
      count := count+1
      if count%3000 == 0 then
        IO.println s!"Checked {count} declarations or inductive blocks"
        (← IO.getStdout).flush
    | none =>
      if pending.contains n then throw <| IO.userError s!"Dependency cycle at {n}"
      if let some s := step? cs c then
        pending := pending.insert n
        stack := (n,some s)::stack
        for d in s.deps do
          if (e.find? d).isNone then stack := (d,none)::stack
      else
        let leader ← match c with
          | .ctorInfo v => pure v.induct
          | .recInfo v => pure v.all.head!
          | .inductInfo v => pure v.all.head!
          | _ => throw <| IO.userError s!"Unsupported declaration {n}"
        if (e.find? leader).isSome then throw <| IO.userError s!"Missing generated name {n}"
        stack := (leader,none)::stack
  for (n,c) in cs do
    let some v := e.find? n | throw <| IO.userError s!"Skipped {n}"
    match c, v with
    | .ctorInfo a, .ctorInfo b => if a == b then continue
    | .recInfo a, .recInfo b => if a == b then continue
    | .ctorInfo _, _ | .recInfo _, _ => pure ()
    | _, _ => if v.type == c.type && v.value? true == c.value? true then continue
    throw <| IO.userError s!"Declaration mismatch for {n}"
  return e

def checkAxioms (e : Kernel.Environment) (seeds : Array Name) : IO Unit := do
  for n in seeds do
    let some (.thmInfo _) := e.find? n | throw <| IO.userError s!"Missing result {n}"
  let mut todo := seeds
  let mut seen : NameSet := {}
  let mut found := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := e.find? n | throw <| IO.userError s!"Unknown dependency {n}"
    match c with
    | .axiomInfo _ =>
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw <| IO.userError s!"Unexpected axioms include {n}"
      found := found.push n
    | .inductInfo i => todo := todo ++ i.ctors.toArray
    | _ => pure ()
    for d in c.getUsedConstantsAsSet do todo := todo.push d
  if seeds.size == 1 then
    IO.println s!"Rechecked {seeds[0]!} with {found}"
  else
    IO.println s!"Axioms across this group of theorems: {found}"

def replay (src : Environment) (seeds : Array Name) (foundation : Name) : IO Unit := do
  let selected ← inspect src seeds
  let base ← importModules #[{module := foundation}] {}
  if base.header.trustLevel != 0 then throw <| IO.userError "Trust level must be zero"
  IO.println s!"Checking against {foundation} (trust level {base.header.trustLevel})."
  (← IO.getStdout).flush
  for (n,c) in selected do
    for d in c.getUsedConstantsAsSet do
      if !selected.contains d && (base.toKernelEnv.find? d).isNone then
        throw <| IO.userError s!"Undeclared dependency {d} required by {n}"
  let checked ← submit base.toKernelEnv selected
  checkAxioms checked seeds
  if foundation == `Init then
    for n in roots do checkAxioms checked #[n]

def audit : IO Unit := do
  let start ← IO.monoMsNow
  let src ← importModules #[{module := `GraphGuarantee}, {module := `RoundingAssertion}] {}
  let mut math := roots
  let mut helper := #[]
  let mut allNames : NameSet := {}
  let mut count := 0
  for m in src.header.modules, info in src.header.moduleData do
    if !project m.module then continue
    for c in info.constants do
      if allNames.contains c.name then continue
      allNames := allNames.insert c.name
      count := count+1
      if c matches .axiomInfo _ then throw <| IO.userError s!"Project axioms include {c.name}"
      if c matches .thmInfo _ then
        -- Some elaborator records store Lean expressions. The generated
        -- projection lemmas for these records need Lean.Expr. They have a
        -- separate pass so the mathematical pass requires only Init.
        if [`PTContext,`PTRecords].contains m.module then helper := helper.push c.name
        else if !roots.contains c.name then math := math.push c.name
  IO.println s!"Project: {count} distinct declarations, {math.size+helper.size} theorem declarations, no project axioms."
  IO.println "Mathematical proofs and program analysis"
  replay src math `Init
  IO.println "Elaborator support records"
  replay src helper `Lean.Expr
  IO.println s!"Kernel replay succeeded in {(← IO.monoMsNow)-start} ms."

end KernelAudit

def main : IO Unit := do
  initSearchPath (← getBuildDir)
  let worker ← IO.asTask KernelAudit.audit
  IO.ofExcept worker.get

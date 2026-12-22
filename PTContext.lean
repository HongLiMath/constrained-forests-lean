import PolySelect
import Lean.Elab.Command
import Lean.Meta.Check
import Lean.Meta.Match.MatcherApp.Basic
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Meta
namespace ConstrainedForest.PT.Checker
/-! The elaborator builds proof terms using the rules of the bounded iteration language. All output declarations are theorems checked by the kernel. -/

def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

structure Slot where
  term : Expr
  type : Expr
  kind : Expr
  evidence : Expr
  deriving Inhabited

structure Param where
  term : Expr
  kind : Expr
  code : Option Expr := none
  deriving Inhabited

structure Ctx where
  world : Expr
  point : Expr
  slots : Array Slot := #[]
  params : Array Param := #[]
  deriving Inhabited

def dom (W : Expr) := app ``Scope.dom #[W]
def Ctx.lift (Γ : Ctx) (e : Expr) :=
  Expr.lam `i (dom Γ.world) (e.abstract #[Γ.point]) .default
def Ctx.all (Γ : Ctx) (e : Expr) :=
  Expr.forallE `i (dom Γ.world) (e.abstract #[Γ.point]) .default
def Ctx.ok (Γ : Ctx) (ty k e : Expr) := app ``Ok #[Γ.world,Γ.lift ty,k,Γ.lift e]
def Ctx.kindTy (Γ : Ctx) (ty : Expr) := app ``Kind #[Γ.world,Γ.lift ty]
def Ctx.codec (Γ : Ctx) (ty k : Expr) := app ``Codec #[Γ.world,Γ.lift ty,k]
def Ctx.reindex (Γ : Ctx) (Y f j : Expr) : Ctx × Expr :=
  let W := Γ.world
  let r := app ``Map.go #[Y,W,f,j]
  let change := fun (e : Expr) => e.replaceFVar Γ.point r
  let pre := fun e k => app ``Kind.pre #[W,Y,Γ.lift e,k,f]
  let vs := Γ.slots.map fun v =>
    let hv := app ``Ok.weaken #[W,Y,Γ.lift v.type,v.kind,Γ.lift v.term,v.evidence,f]
    Slot.mk (change v.term) (change v.type) (pre v.type v.kind) hv
  let ps := Γ.params.map fun p =>
    let c := p.code.map (fun t => app ``Codec.pre #[W,Y,Γ.lift p.term,p.kind,t,f])
    Param.mk (change p.term) (pre p.term p.kind) c
  (⟨Y,j,vs,ps⟩,r)

def Ctx.localProof (Γ : Ctx) (e : Expr) : Option Expr :=
  (Γ.slots.find? (fun v => v.term == e)).map Slot.evidence

def Ctx.withPull (Γ : Ctx) (k : Ctx → Expr → MetaM Expr) : MetaM Expr := do
  withLocalDecl `Y .implicit (mkConst ``Scope) fun Y =>
    withLocalDeclD `σ (app ``Map #[Y,Γ.world]) fun f =>
      withLocalDeclD `j (dom Y) fun j => do
        let (Δ,r) := Γ.reindex Y f j
        let h ← k Δ r
        mkLambdaFVars #[Y,f] h

def Ctx.withArg (Γ : Ctx) (n : Name) (ty k : Expr)
    (next : Ctx → Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD n (Γ.all ty) fun a =>
    let x := mkApp a Γ.point
    withLocalDeclD `hx (Γ.ok ty k x) fun h => do
      let Δ := {Γ with slots := Γ.slots.push ⟨x,ty,k,h⟩}
      mkLambdaFVars #[a,h] (← next Δ x)

def tyName (n : Name) : Name := `ConstrainedForest.PT.Shape ++ n
def cName (n : Name) : Name := `ConstrainedForest.PT.Storage ++ n
def proofName (n : Name) : Name := `ConstrainedForest.PT.Rules ++ n

def Ctx.unaryK (Γ : Ctx) (n : Name) (a k : Expr) :=
  app n #[Γ.world,Γ.lift a,k]
def Ctx.binaryK (Γ : Ctx) (n : Name) (a b k l : Expr) :=
  app n #[Γ.world,Γ.lift a,Γ.lift b,k,l]

/-- Build the computational kind of a dependent family of types. -/
partial def kind (Γ : Ctx) (t : Expr) : MetaM Expr := do
  if let some p := Γ.params.find? (fun p => p.term == t) then return p.kind
  let W := Γ.world
  if let .forallE _ a b _ := t then
    unless b.hasLooseBVars do return Γ.binaryK ``Kind.arr a b (← kind Γ a) (← kind Γ b)
  let xs := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Nat => return app ``kNat #[W]
  | some ``Bool => return app ``kBool #[W]
  | some ``Int => return app ``kInt #[W]
  | some ``Rat => return app ``kRat #[W]
  | some ``Unit => return app ``kUnit #[W]
  | some ``Fin => return app ``kFin #[W,Γ.lift xs[0]!]
  | some ``List => return Γ.unaryK ``Kind.seq xs[0]! (← kind Γ xs[0]!)
  | some ``Option => return Γ.unaryK ``Kind.opt xs[0]! (← kind Γ xs[0]!)
  | some ``Prod => return Γ.binaryK ``Kind.pair xs[0]! xs[1]! (← kind Γ xs[0]!) (← kind Γ xs[1]!)
  | some ``Sum => return Γ.binaryK ``Kind.sum xs[0]! xs[1]! (← kind Γ xs[0]!) (← kind Γ xs[1]!)
  | some ``Subtype =>
    return app ``Kind.sub #[W,Γ.lift xs[0]!,Γ.lift xs[1]!,← kind Γ xs[0]!]
  | some n =>
    if (← getEnv).contains (tyName n) then
      let mut pars := #[W]
      for x in xs do
        pars := pars.push (Γ.lift x)
        if ← isType x then pars := pars.push (← kind Γ x)
      return app (tyName n) pars
  | _ => pure ()
  let u ← whnfD t
  if u != t then return ← kind Γ u
  throwError "No family representation for {t}"

def checked (Γ : Ctx) (e h : Expr) : MetaM Unit := do
  let ty ← inferType e
  let expected := Γ.ok ty (← kind Γ ty) e
  try
    check h
    let got ← inferType h
    unless ← isDefEq got expected do
      throwError "Expected {expected}, obtained {got}"
  catch ex =>
    throwError "Invalid cost certificate for {e}: {ex.toMessageData}"
end ConstrainedForest.PT.Checker

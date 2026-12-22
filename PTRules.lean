import PTRecords
import PTLogic
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Meta
namespace ConstrainedForest.PT.Checker
/-! Constructor rules for elementary applications. No rule in this module concerns graph algorithms. -/
abbrev Gen := Ctx → Expr → MetaM Expr

def Ctx.one (Γ : Ctx) (name : Name) (a h : Expr) : MetaM Expr := do
  let ty := (← getConstInfo name).type
  return app ``Read.one (#[Γ.world] ++ ty.getAppArgs ++ #[Γ.lift a,mkConst name,h])

def Ctx.two (Γ : Ctx) (name : Name) (a b h k : Expr) : MetaM Expr := do
  let ty := (← getConstInfo name).type
  return app ``Read.two (#[Γ.world] ++ ty.getAppArgs ++ #[Γ.lift a,Γ.lift b,mkConst name,h,k])

def Ctx.constant? (Γ : Ctx) (e : Expr) : MetaM (Option Expr) := do
  if e.containsFVar Γ.point.fvarId! then return none
  let t ← whnf (← inferType e)
  let name ← match t.getAppFn.constName? with
    | some ``Nat => pure ``Word.count
    | some ``Bool => pure ``Word.flag
    | some ``Rat => pure ``Word.frac
    | some ``Int => pure ``Word.integer
    | some ``Fin => return some (app ``Read.const #[Γ.world,
        app ``Word.count #[app ``Fin.val #[t.getAppArgs[0]!,e]]])
    | some ``Unit => return some (mkConst ``True.intro)
    | _ => return none
  return some (app ``Read.const #[Γ.world,app name #[e]])

def Ctx.applyTerm (Γ : Ctx) (f a hf ha : Expr) : MetaM Expr := do
  let .forallE _ t u _ ← whnf (← inferType f) | throwError "Non-function {f}"
  if u.hasLooseBVars then throwError "Dependent application {f} to {a}"
  return app ``Ok.app #[Γ.world,Γ.lift t,Γ.lift u,← kind Γ t,← kind Γ u,Γ.lift a,Γ.lift f,hf,ha]

partial def cleanArrows (a : Expr) : Expr :=
  match a.headBeta with
  | .forallE n t u b => .forallE n (cleanArrows t) (cleanArrows u) b
  | x => x

def Ctx.lam (Γ : Ctx) (e : Expr) (go : Gen) : MetaM Expr := do
  let .forallE n t u _ ← whnf (← inferType e) | throwError "Expected a function {e}"
  let u := cleanArrows u
  if u.hasLooseBVars then throwError "Dependent abstraction {e}"
  let action ← Γ.withPull fun Δ r => do
    let d := t.replaceFVar Γ.point r
    Δ.withArg n d (← kind Δ d) fun Φ x =>
      go Φ ((mkApp (e.replaceFVar Γ.point r) x).headBeta)
  return app ``Ok.lam #[Γ.world,Γ.lift t,Γ.lift u,← kind Γ t,← kind Γ u,Γ.lift e,action]

def mathOp (go : Gen) (Γ : Ctx) (n : Name) (xs : Array Expr) : MetaM (Option Expr) := do
  let un (op : Name) : MetaM (Option Expr) := do
    let a := xs.back!
    return some (← Γ.one op a (← go Γ a))
  let bin (op : Name) : MetaM (Option Expr) := do
    let a := xs[xs.size-2]!
    let b := xs.back!
    return some (← Γ.two op a b (← go Γ a) (← go Γ b))
  let byType (nn nq ni : Name) := do
    let t ← whnf xs[0]!
    if t.isConstOf ``Nat then bin nn
    else if t.isConstOf ``Int then bin ni
    else bin nq
  match n with
  | ``Bool.and => bin ``Two.and
  | ``Bool.or => bin ``Two.or
  | ``Bool.not => un ``One.not
  | ``Nat.succ => un ``One.succ
  | ``HAdd.hAdd => byType ``Two.nadd ``Two.radd ``Two.iadd
  | ``HSub.hSub => byType ``Two.nsub ``Two.rsub ``Two.isub
  | ``HMul.hMul => byType ``Two.nmul ``Two.rmul ``Two.rmul
  | ``HDiv.hDiv => byType ``Two.ndiv ``Two.rdiv ``Two.rdiv
  | ``HMod.hMod => byType ``Two.nmod ``Two.imod ``Two.imod
  | ``Max.max => bin ``Two.nmax
  | ``Min.min => bin ``Two.nmin
  | ``HPow.hPow => if xs[1]!.isConstOf ``Int then un ``One.exp else bin ``Two.rpow
  | ``Int.toNat => un ``One.fromNat
  | ``Neg.neg => un (if xs[0]!.isConstOf ``Int then ``One.neg else ``One.rneg)
  | ``Inv.inv => un ``One.rinv
  | ``Int.cast =>
    if xs.back!.isAppOf ``Rat.floor then
      let a := xs.back!.appArg!
      return some (← Γ.one ``One.rfloor a (← go Γ a))
    un ``One.fromInt
  | ``Nat.cast => un (if xs[0]!.isConstOf ``Int then ``One.toInt else ``One.toRat)
  | ``Fin.val | ``Fin.castSucc | ``Subtype.val | ``id => return some (← go Γ xs.back!)
  | ``Fin.mk | ``Subtype.mk => return some (← go Γ xs[xs.size-2]!)
  | ``List.sum => return some (app (if xs[0]!.isConstOf ``Rat then ``Ok.sumRat else ``Ok.sumNat) #[Γ.world,Γ.lift xs.back!,← go Γ xs.back!])
  | _ => return none
end ConstrainedForest.PT.Checker

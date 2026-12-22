import PTSpine
import PTVariants
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Meta
namespace ConstrainedForest.PT.Checker
/-! Syntax-directed derivation of uniform operation bounds. The definitions inspected here are the same constants as in the cost proof. -/

partial def coding (go : Gen) (Γ : Ctx) (t : Expr) : MetaM Expr := do
  if let some p := Γ.params.find? (fun p => p.term == t) then
    if let some c := p.code then return c
    throwError "Missing coding parameter for {t}"
  let W := Γ.world
  let xs := t.getAppArgs
  if let some n := t.getAppFn.constName? then
    if (← getEnv).contains (cName n) then
      let mut args := #[W]
      for x in xs do
        args := args.push (Γ.lift x)
        if ← isType x then args := args.push (← kind Γ x) |>.push (← coding go Γ x)
        else args := args.push (← go Γ x)
      return app (cName n) args
  let unary (n : Name) := do
    let a := xs[0]!
    return app n ((← Γ.tyArgs #[a]) ++ #[← coding go Γ a])
  let binary (n : Name) := do
    let a := xs[0]!
    let b := xs[1]!
    return app n ((← Γ.tyArgs #[a,b]) ++ #[← coding go Γ a,← coding go Γ b])
  if let .forallE _ a b _ := t then
    let aa ← whnf a
    if aa.isAppOf ``Fin && !b.hasLooseBVars then
      let n := aa.getAppArgs[0]!
      return app ``Codec.fn ((← Γ.tyArgs #[b]) ++ #[← coding go Γ b,Γ.lift n,← go Γ n])
  match t.getAppFn.constName? with
  | some ``Nat => return app ``Codec.nat #[W]
  | some ``Bool => return app ``Codec.bool #[W]
  | some ``Rat => return app ``Codec.rat #[W]
  | some ``Int => return app ``Codec.int #[W]
  | some ``Fin => return app ``Codec.fin #[W,Γ.lift xs[0]!]
  | some ``List => unary ``Codec.seq
  | some ``Option => unary ``Codec.opt
  | some ``Prod => binary ``Codec.pair
  | some ``Sum => binary ``Codec.sum
  | some ``Subtype =>
    return app ``Codec.sub ((← Γ.tyArgs #[xs[0]!]) ++ #[← coding go Γ xs[0]!,Γ.lift xs[1]!])
  | _ =>
    let u ← whnfD t
    if u != t then return ← coding go Γ u
    throwError "Missing encoding for {t}"

partial def comp (go : Gen) (Γ : Ctx) (p d : Expr) : MetaM Expr := do
  let xs := p.getAppArgs
  let d := d.consumeMData.headBeta
  if d.isAppOf ``id || d.isAppOf ``inferInstanceAs || d.isAppOf ``inferInstance then return ← comp go Γ p d.appArg!
  if let .forallE _ a b _ := p then
    if !b.hasLooseBVars && d.isAppOf ``forall_prop_decidable && d.appArg!.isLambda then
      let dp := d.appFn!.appArg!
      let dq := d.appArg!.bindingBody!
      if !dq.hasLooseBVars then
        return app ``Ok.imp #[Γ.world,Γ.lift a,Γ.lift b,Γ.lift dp,Γ.lift dq,
          ← comp go Γ a dp,← comp go Γ b dq]
  if p.isAppOf ``FG.Adj || (p.getAppFn.constName?.any fun n => n.getRoot == `ConstrainedForest) then
    if let some v ← unfoldDefinition? p then
      if let some u ← unfoldDefinition? d then return ← comp go Γ v (if u.isAppOf ``inferInstanceAs then u.appArg! else u)
  match p.getAppFn.constName? with
  | some ``And | some ``Or =>
    let inst := d.getAppArgs
    if inst.size < 2 then throwError "Binary decision instance {d}"
    let dp := inst[inst.size-2]!
    let dq := inst.back!
    return app (if p.isAppOf ``And then ``Ok.and else ``Ok.or)
      #[Γ.world,Γ.lift xs[0]!,Γ.lift xs[1]!,Γ.lift dp,Γ.lift dq,
        ← comp go Γ xs[0]! dp,← comp go Γ xs[1]! dq]
  | some ``Not | some ``Ne =>
    let t := if p.isAppOf ``Not then xs[0]! else mkApp3 (mkConst ``Eq [.succ .zero]) xs[0]! xs[1]! xs[2]!
    let dp := d.appArg!
    return app ``Ok.not #[Γ.world,Γ.lift t,Γ.lift dp,← comp go Γ t dp]
  | some ``Eq =>
    let t := xs[0]!
    let a := xs[1]!
    let b := xs[2]!
    return app ``Codec.eq ((← Γ.tyArgs #[t]) ++
      #[← coding go Γ t,Γ.lift a,Γ.lift b,Γ.lift d,← go Γ a,← go Γ b])
  | some ``LT.lt | some ``LE.le =>
    let lt := p.isAppOf ``LT.lt
    let q := (← whnf xs[0]!).isConstOf ``Rat
    let op := if lt then (if q then ``Two.rlt else ``Two.nlt)
      else (if q then ``Two.rle else ``Two.nle)
    let a := xs[2]!
    let b := xs[3]!
    Γ.two op a b (← go Γ a) (← go Γ b)
  | some ``Membership.mem =>
    let a := xs.back!
    let s := xs[xs.size-2]!
    let t ← inferType a
    return app ``Ok.mem ((← Γ.tyArgs #[t]) ++
      #[Γ.lift s,Γ.lift a,Γ.lift d,← coding go Γ t,← go Γ a,← go Γ s])
  | _ => throwError "Decision for {p}"

def branched (go : Gen) (Γ : Ctx) (e : Expr) (n : Name) : MetaM (Option Expr) := do
  if (← getMatcherInfo? n).isSome then
    let info ← getConstInfoDefn n
    let v := info.value.instantiateLevelParams info.levelParams e.getAppFn.constLevels!
    return some (← go Γ (mkAppN v e.getAppArgs).headBeta)
  let xs := e.getAppArgs
  let act (rule : Name) (nb : Nat) (spec : Bool := false) : MetaM (Option Expr) := do
    let out ← inferType e
    let pre ← if spec then pure #[Γ.world,Γ.lift xs[0]!,Γ.lift out,← kind Γ out]
              else Γ.tyArgs ((xs.extract 0 nb).push out)
    let args := xs.extract (nb+1) xs.size
    return some (app rule (pre ++ args.map Γ.lift ++ (← args.mapM (go Γ))))
  match n with
  | ``List.casesOn => act ``Ok.listCase 1
  | ``Option.casesOn => act ``Ok.optCase 1
  | ``Sum.casesOn => act ``Ok.sumCase 2
  | ``Prod.casesOn => act ``Ok.prodCase 2
  | ``Instance.TrailSystem.Link.casesOn => act ``Ok.linkCase 1 true
  | ``Instance.TrailSystem.Pin.casesOn => act ``Ok.pinCase 1 true
  | ``Instance.Action.casesOn => act ``Ok.actionCase 1 true
  | ``Prod.swap =>
    return some (app ``Ok.swap ((← Γ.tyArgs #[xs[0]!,xs[1]!]) ++ #[Γ.lift xs[2]!,← go Γ xs[2]!]))
  | _ => return none

def specialize (go : Gen) (Γ : Ctx) (e : Expr) : MetaM Expr := do
  let xs := e.getAppArgs
  let .const n _ := e.getAppFn | throwError "Unknown variable {e}"
  let some info := (← getEnv).find? n | throwError "Unknown declaration {n}"
  let pr ← getProjectionFnInfo? n
  let arity := match pr with
    | some p => if n.getRoot == `ConstrainedForest then p.numParams+1 else info.type.getForallArity
    | none => info.type.getForallArity
  if xs.size < arity then return ← Γ.lam e go
  if xs.size > arity then
    let f := e.appFn!
    let a := e.appArg!
    return ← Γ.applyTerm f a (← go Γ f) (← go Γ a)
  if (← getEnv).contains (proofName n) then return ← fromRule go (coding go) Γ n xs
  if let some h ← branched go Γ e n then return h
  if n == ``HPow.hPow && xs[0]!.isConstOf ``Nat && !xs.back!.containsFVar Γ.point.fvarId! then
    let a := xs[xs.size-2]!
    return app `ConstrainedForest.PT.Ok.npow #[Γ.world,Γ.lift a,xs.back!,← go Γ a]
  if n == ``Min.min && xs[xs.size-2]!.isAppOf ``Int.toNat && xs[xs.size-2]!.appArg!.isAppOf ``Rat.floor then
    let a := xs[xs.size-2]!.appArg!.appArg!
    let b := xs.back!
    return ← Γ.two ``Two.bounded a b (← go Γ a) (← go Γ b)
  if n == ``List.erase then
    let ty := xs[0]!
    let inst := xs[1]!
    let law ← synthInstance (mkApp2 (mkConst ``LawfulBEq [.zero]) ty inst)
    let s := xs[2]!
    let x := xs[3]!
    return app `ConstrainedForest.PT.Ok.erase ((← Γ.tyArgs #[ty]) ++
      #[Γ.lift s,Γ.lift x,Γ.lift inst,Γ.lift law,← coding go Γ ty,← go Γ s,← go Γ x])
  if n == ``Nat.log2 then
    let v := xs[0]!
    if v.isAppOf ``Rat.den then return ← Γ.one ``One.denominator v.appArg! (← go Γ v.appArg!)
    if v.isAppOf ``Int.toNat && v.appArg!.isAppOf ``Rat.num then
      return ← Γ.one ``One.numerator v.appArg!.appArg! (← go Γ v.appArg!.appArg!)
  if n == ``Int.cast && xs.back!.isAppOf `ConstrainedForest.Rounding.digit then
    let some a ← unfoldDefinition? xs.back! | throwError "Floor not reducible"
    return ← Γ.one ``One.rfloor a.appArg! (← go Γ a.appArg!)
  if let some h ← mathOp go Γ n xs then return h
  if let some h ← containerOp go Γ n xs then return h
  if n == ``Decidable.decide then return ← comp go Γ xs[0]! xs[1]!
  if n == ``OfNat.ofNat then
    let t ← whnf xs[0]!
    if t.isAppOf ``Fin then
      let m := t.appArg!
      return app ``Ok.finLit #[Γ.world,Γ.lift m,xs[1]!,Γ.lift xs[2]!.getAppArgs[1]!,← go Γ m]
  if n == ``BEq.beq || n == ``bne then
    let a := xs[2]!
    let b := xs[3]!
    let ty := xs[0]!
    let inst := xs[1]!
    if inst.isAppOf ``instBEqOfDecidableEq then
      let dp := mkApp2 inst.appArg! a b
      let h := app ``Codec.eq ((← Γ.tyArgs #[ty]) ++
        #[← coding go Γ ty,Γ.lift a,Γ.lift b,Γ.lift dp,← go Γ a,← go Γ b])
      if n == ``BEq.beq then return h
      let u := mkAppN (mkConst ``BEq.beq [.zero]) xs
      return ← Γ.one ``One.not u h
    let law ← synthInstance (mkApp2 (mkConst ``LawfulBEq [.zero]) ty inst)
    return app (if n == ``BEq.beq then ``Ok.beq else ``Ok.bne)
      ((← Γ.tyArgs #[ty]) ++ #[Γ.lift a,Γ.lift b,Γ.lift inst,Γ.lift law,← coding go Γ ty,
        ← go Γ a,← go Γ b])
  if n == ``dite then
    let condPf ← comp go Γ xs[1]! xs[2]!
    let branch (e : Expr) : MetaM Expr :=
      Γ.withPull fun Δ r => do
        let v := e.replaceFVar Γ.point r
        let .forallE _ d _ _ ← whnf (← inferType v) | throwError "Invalid dependent branch"
        withLocalDeclD `hx (Δ.all d) fun h => do
          mkLambdaFVars #[h] (← go Δ (mkApp v (mkApp h Δ.point)).headBeta)
    return app ``Ok.dite ((← Γ.tyArgs #[xs[0]!]) ++ #[Γ.lift xs[1]!,Γ.lift xs[2]!,
      condPf,Γ.lift xs[3]!,Γ.lift xs[4]!,← branch xs[3]!,← branch xs[4]!])
  if n == ``ite then
    return app ``Ok.ite ((← Γ.tyArgs #[xs[0]!]) ++ #[Γ.lift xs[1]!,Γ.lift xs[2]!,
      ← comp go Γ xs[1]! xs[2]!,Γ.lift xs[3]!,Γ.lift xs[4]!,← go Γ xs[3]!,← go Γ xs[4]!])
  if pr.isSome && n.getRoot == `ConstrainedForest then return ← getField go Γ n xs.back!
  if let .ctorInfo _ := info then return ← makeFields go Γ n xs
  throwError "No rule {n}"

partial def prove (Γ : Ctx) (e : Expr) : MetaM Expr := do
  let t := e.consumeMData.headBeta
  if let some h := Γ.localProof t then return h
  if let .letE _ _ v b _ := t then return ← prove Γ (b.instantiate1 v)
  if t.isLambda then return ← Γ.lam t prove
  if let some h ← Γ.constant? t then return h
  if !t.getAppFn.isConst && t.isApp then
    let f := t.appFn!
    let a := t.appArg!
    return ← Γ.applyTerm f a (← prove Γ f) (← prove Γ a)
  specialize prove Γ t

open Elab Command in
elab "pt_derive " id:ident : command => liftTermElabM do
  let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  compile prove n
end ConstrainedForest.PT.Checker

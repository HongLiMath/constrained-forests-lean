import PTArgmin
import PTState
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
theorem Fits.opt {X : Scope} {A : X.dom → Type} {K : Kind X A} (h : Fits K) : Fits K.opt := by
  obtain ⟨c,b,hb,hl⟩ := h.on.opt
  exact ⟨c,b,hb,fun i x => hl i x (by simp)⟩
theorem Fits.forest {X : Scope} {I : X.dom → Instance} (h : Ok (kInst X) I) :
    Fits (Shape.ConstrainedForest.Instance.Forest X I) := by
  apply (Fits.mask (n:=fun i => (I i).m) h.2.1).field (B:=fun i => (I i).Forest)
    (fun _ => Instance.Forest.edges)
  intro i a b e
  cases a
  cases b
  simp_all
end ConstrainedForest.PT
open Lean Meta
namespace ConstrainedForest.PT.Checker
partial def bound (go : Gen) (Γ : Ctx) (t : Expr) : MetaM Expr := do
  let a ← whnfD t
  let W := Γ.world
  if a.isConstOf ``Bool then return app ``Fits.bool #[W]
  if a.isAppOf ``Fin then
    let n := a.appArg!
    return app ``Fits.fin #[W,Γ.lift n,← go Γ n]
  if a.isAppOf ``Option then
    let t := a.appArg!
    return app ``Fits.opt ((← Γ.tyArgs #[t]) ++ #[← bound go Γ t])
  if a.isAppOf ``Blocks then
    let n := (← whnfD a.appArg!).appArg!
    return app ``Fits.blocks #[W,Γ.lift n,← go Γ n]
  if a.isAppOf ``Instance.Forest then
    let i := a.appArg!
    return app ``Fits.forest #[W,Γ.lift i,← go Γ i]
  if let .forallE _ d r _ := a then
    let k ← whnfD d
    if k.isAppOf ``Fin && !r.hasLooseBVars then
      let n := k.appArg!
      return app ``Fits.fn ((← Γ.tyArgs #[r]) ++ #[Γ.lift n,← bound go Γ r,← go Γ n])
  if a.isAppOf ``Prod then
    let p := a.appFn!.appArg!
    let q := a.appArg!
    return app ``Fits.pair ((← Γ.tyArgs #[p,q]) ++ #[← bound go Γ p,← bound go Γ q])
  throwError "No static bound for {t}"

def scan (go : Gen) (Γ : Ctx) (e : Expr) : MetaM Expr := do
  let xs := e.getAppArgs
  let left := e.isAppOf ``List.foldl
  let a := if left then xs[1]! else xs[0]!
  let b := if left then xs[0]! else xs[1]!
  let args := #[xs[4]!,xs[3]!,xs[2]!]
  return app (if left then ``Fits.foldl else ``Fits.foldr)
    ((← Γ.tyArgs #[a,b]) ++ args.map Γ.lift ++ #[← bound go Γ b] ++ (← args.mapM (go Γ)))

partial def derive (Γ : Ctx) (e : Expr) : MetaM Expr := do
  let t := e.consumeMData.headBeta
  if let some h := Γ.localProof t then return h
  if let .letE _ _ v b _ := t then return ← derive Γ (b.instantiate1 v)
  if t.isLambda then return ← Γ.lam t derive
  if let some h ← Γ.constant? t then return h
  if !t.getAppFn.isConst && t.isApp then
    let f := t.appFn!
    let a := t.appArg!
    return ← Γ.applyTerm f a (← derive Γ f) (← derive Γ a)
  if let some n := t.getAppFn.constName? then
    if (`ConstrainedForest.PT.Form).isPrefixOf n then
      if let some u ← unfoldDefinition? t then return ← derive Γ u
  if t.isAppOfArity ``List.foldl 5 || t.isAppOfArity ``List.foldr 5 then return ← scan derive Γ t
  specialize derive Γ t

def alternative (go : Gen) (n r : Name) : MetaM Unit :=
  certificate n fun Γ args vs ty => do
    let b := app n args
    let k ← kind Γ ty
    let goal ← mkForallFVars vs (Γ.ok ty k b)
    let arity := (← getConstInfo r).type.getForallArity
    let mut eq := app r (args.extract 0 arity)
    for a in args.extract arity args.size do
      eq ← mkAppM ``congrFun #[eq,a]
    let p ← inferType eq
    unless p.isAppOf ``Eq do throwError "Expected an equality for {n}"
    let a := p.appFn!.appArg!
    let h ← go Γ a
    let body := app ``Ok.congr #[Γ.world,Γ.lift ty,k,Γ.lift a,Γ.lift b,h,Γ.lift eq]
    let proof ← mkLambdaFVars vs body
    addDecl (.thmDecl {
      name := proofName n
      type := goal
      value := proof
      levelParams := []
    })

open Elab Command in
elab "pt_via " id:ident " using " eq:ident : command => liftTermElabM do
  let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  let r ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo eq
  alternative derive n r
end ConstrainedForest.PT.Checker

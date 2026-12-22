import PTRules
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Meta
namespace ConstrainedForest.PT.Checker
/-! Elaboration of ordinary operations on finite collections. -/
def Ctx.tyArgs (Γ : Ctx) (ts : Array Expr) : MetaM (Array Expr) := do
  return #[Γ.world] ++ ts.map Γ.lift ++ (← ts.mapM (kind Γ))

def containerOp (go : Gen) (Γ : Ctx) (n : Name) (xs : Array Expr) : MetaM (Option Expr) := do
  let call (rule : Name) (ts args : Array Expr) (hs : Option (Array Expr) := none) :
      MetaM (Option Expr) := do
    let pars ← Γ.tyArgs ts
    let ps ← (hs.getD args).mapM (go Γ)
    return some (app rule (pars ++ args.map Γ.lift ++ ps))
  let at1 (name : Name) (as : Array Nat) := call name #[xs[0]!] (as.map (xs[·]!))
  let at2 (name : Name) (as : Array Nat) := call name #[xs[0]!,xs[1]!] (as.map (xs[·]!))
  match n with
  | ``Prod.mk => at2 ``Ok.mk #[2,3]
  | ``Prod.fst => at2 ``Ok.fst #[2]
  | ``Prod.snd => at2 ``Ok.snd #[2]
  | ``List.nil => at1 ``Ok.nil #[]
  | ``List.cons => call ``Ok.cons #[xs[0]!] #[xs[2]!,xs[1]!] (some #[xs[1]!,xs[2]!])
  | ``HAppend.hAppend =>
    let a ← whnf xs[0]!
    call ``Ok.append #[a.getAppArgs[0]!] #[xs[4]!,xs[5]!]
  | ``List.map => at2 ``Ok.map #[3,2]
  | ``List.flatMap => at2 ``Ok.flatMap #[3,2]
  | ``List.filterMap => at2 ``Ok.filterMap #[3,2]
  | ``List.flatten => at1 ``Ok.flatten #[1]
  | ``List.length => at1 ``Ok.length #[1]
  | ``List.head? => at1 ``Ok.head #[1]
  | ``List.headD => at1 ``Ok.headD #[1,2]
  | ``List.tail => at1 ``Ok.tail #[1]
  | ``List.reverse => at1 ``Ok.reverse #[1]
  | ``List.isEmpty => at1 ``Ok.isEmpty #[1]
  | ``List.filter => at1 ``Ok.filter #[2,1]
  | ``List.any => at1 ``Ok.any #[1,2]
  | ``List.all => at1 ``Ok.all #[1,2]
  | ``List.find? => at1 ``Ok.find #[2,1]
  | ``List.finRange => call ``Ok.finRange #[] #[xs[0]!]
  | ``List.range => call ``Ok.range #[] #[xs[0]!]
  | ``List.replicate => at1 ``Ok.replicate #[1,2]
  | ``List.ofFn => at1 ``Ok.fn #[1,2]
  | ``List.take => at1 ``Ok.take #[2,1]
  | ``List.drop => at1 ``Ok.drop #[2,1]
  | ``List.get =>
    let j := xs[2]!
    let len := (← whnf (← inferType j)).getAppArgs[0]!
    let k := app ``Fin.val #[len,j]
    let h := app ``Fin.isLt #[len,j]
    return some (app ``Ok.get ((← Γ.tyArgs #[xs[0]!]) ++
      #[Γ.lift xs[1]!,Γ.lift k,← go Γ xs[1]!,← go Γ j,Γ.lift h]))
  | ``GetElem.getElem =>
    let arr := xs[xs.size-3]!
    let j := xs[xs.size-2]!
    let a := (← whnf (← inferType arr)).getAppArgs[0]!
    return some (app ``Ok.get ((← Γ.tyArgs #[a]) ++
      #[Γ.lift arr,Γ.lift j,← go Γ arr,← go Γ j,Γ.lift xs.back!]))
  | ``Option.none => at1 ``Ok.none #[]
  | ``Option.some => at1 ``Ok.some #[1]
  | ``Option.getD => at1 ``Ok.getD #[1,2]
  | ``Option.map => at2 ``Ok.mapOpt #[3,2]
  | ``Option.elim => at2 ``Ok.elimOpt #[2,3,4]
  | ``Option.isSome => at1 ``Ok.isSome #[1]
  | ``Option.isNone => at1 ``Ok.nonempty #[1]
  | ``Sum.inl =>
    let args ← Γ.tyArgs #[xs[0]!,xs[1]!]
    return some (app ``Ok.inl (args.pop ++ #[Γ.lift xs[2]!,args.back!,← go Γ xs[2]!]))
  | ``Sum.inr =>
    let args ← Γ.tyArgs #[xs[0]!,xs[1]!]
    return some (app ``Ok.inr (args.pop.pop ++ #[args.back!,Γ.lift xs[2]!,args[3]!,← go Γ xs[2]!]))
  | _ => return none
end ConstrainedForest.PT.Checker

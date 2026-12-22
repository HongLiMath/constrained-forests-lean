import PTListRules
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Meta
namespace ConstrainedForest.PT.Checker
/-! Each algorithm definition gets a uniform theorem whose hypotheses concern only the accessibility of its arguments. Polymorphic routines that test equality take an injective encoding. -/

def eqBinder (a : Expr) : Bool :=
  let rec search (t : Expr) (idx : Nat) : Bool :=
    match t with
    | .forallE _ dom body _ =>
      (dom.isAppOf ``DecidableEq && dom.appArg! == mkBVar idx) || search body (idx+1)
    | _ => false
  search a 0

/-- Besides equality tests, materialized histories need a storage codec.
    This list strengthens hypotheses on input types, never on the cost of a routine. -/
def needsCode (n p : Name) (b : Expr) : Bool :=
  eqBinder b ||
    (p == `α && [`ConstrainedForest.PrefixLaw.takeMass,
      `ConstrainedForest.PrefixLaw.line,
      `ConstrainedForest.PrefixLaw.pool,
      `ConstrainedForest.PrefixLaw.lottery,
      `ConstrainedForest.ShortCover.scan,
      `ConstrainedForest.ShortCover.choose].contains n) ||
    (p == `β && [`ConstrainedForest.GreedyPort.issue,
      `ConstrainedForest.GreedyPort.draw,
      `ConstrainedForest.GreedyPort.balance].contains n)

def isParam (t : Expr) : Bool := t.isSort && !t.isProp

abbrev Build := Ctx → Array Expr → Array Expr → Expr → MetaM Unit

partial def signature (n : Name) (Γ : Ctx) (args vs : Array Expr) (ty : Expr) (body : Build) :
    MetaM Unit := do
  let .forallE p t r bi := ty | return ← body Γ args vs ty
  withLocalDeclD p (Γ.all t) fun x => do
    let v := mkApp x Γ.point
    let rest := r.instantiate1 v
    let next := fun (Δ : Ctx) (bs : Array Expr) =>
      signature n Δ (args.push v) ((vs.push x) ++ bs) rest body
    if isParam t then
      withLocalDeclD (p.appendAfter "K") (Γ.kindTy v) fun k => do
        if needsCode n p r then
          withLocalDeclD (p.appendAfter "C") (Γ.codec v k) fun c =>
            next {Γ with params := Γ.params.push ⟨v,k,some c⟩} #[k,c]
        else next {Γ with params := Γ.params.push ⟨v,k,none⟩} #[k]
    else if bi == .instImplicit || (← isProp t) then
      next Γ #[]
    else
      let k ← kind Γ t
      withLocalDeclD (p.appendAfter "P") (Γ.ok t k v) fun h =>
        next {Γ with slots := Γ.slots.push ⟨v,t,k,h⟩} #[h]

def certificate (n : Name) (body : Build) : MetaM Unit := do
  let info ← getConstInfo n
  unless info.levelParams.isEmpty do throwError "Unexpected universes in {n}"
  withLocalDeclD `X (mkConst ``Scope) fun W =>
    withLocalDeclD `i (dom W) fun i =>
      signature n ⟨W,i,#[],#[]⟩ #[] #[W] info.type body

def compile (go : Gen) (n : Name) : MetaM Unit := do
  let d ← getConstInfoDefn n
  certificate n fun Γ args vs ty => do
    let t := Γ.ok ty (← kind Γ ty) (app n args)
    let goal ← mkForallFVars vs t
    let p ← go Γ (mkAppN d.value args).headBeta
    let proof ← mkLambdaFVars vs p
    -- The kernel checks conversion here, including generated matchers that
    -- the elaborator treats as irreducible on neutral discriminants.
    addDecl (.thmDecl {
      name := proofName n
      type := goal
      value := proof
      levelParams := []
    })

def fromRule (go code : Gen) (Γ : Ctx) (n : Name) (xs : Array Expr) : MetaM Expr := do
  let mut pars := #[Γ.world]
  let mut ty := (← getConstInfo n).type
  for x in xs do
    let .forallE p t b bi := ty | throwError "Excess argument to {n}"
    ty := b.instantiate1 x
    pars := pars.push (Γ.lift x)
    if isParam t then
      pars := pars.push (← kind Γ x)
      if needsCode n p b then pars := pars.push (← code Γ x)
    else if bi != .instImplicit && !(← isProp t) then
      pars := pars.push (← go Γ x)
  return app (proofName n) pars

def makeFields (go : Gen) (Γ : Ctx) (n : Name) (xs : Array Expr) : MetaM Expr := do
  let .ctorInfo d ← getConstInfo n | throwError "Expected a constructor: {n}"
  let mut hs := #[]
  for x in xs.extract d.numParams xs.size do
    if !(← isProof x) then hs := hs.push (← go Γ x)
  if hs.isEmpty then throwError "No runtime fields in {n}"
  let mut h := hs.back!
  for v in hs.pop.reverse do
    h ← mkAppM ``And.intro #[v,h]
  return h

def getField (go : Gen) (Γ : Ctx) (n : Name) (arg : Expr) : MetaM Expr := do
  let recName := n.getPrefix
  let some info := getStructureInfo? (← getEnv) recName | throwError "Expected record type {recName}"
  let mut h ← go Γ arg
  let mut active := #[]
  let args := (← whnf (← inferType arg)).getAppArgs
  for f in info.fieldNames do
    let proj := recName ++ f
    if !(← isProof (app proj (args.push arg))) then active := active.push proj
  for name in active.pop do
    let t ← whnf (← inferType h)
    unless t.isAppOf ``And do throwError "Missing projection {n} in {t}"
    if name == n then return app ``And.left (t.getAppArgs.push h)
    h := app ``And.right (t.getAppArgs.push h)
  unless active.back? == some n do throwError "No field {n}"
  return h
end ConstrainedForest.PT.Checker

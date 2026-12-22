import PTContext
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Meta
namespace ConstrainedForest.PT.Checker
/-! Structure kinds are products of the kinds of their data fields. Proof fields carry no runtime information. -/
structure FieldInfo where
  name : Name
  ty : Expr
  proj : Expr
  deriving Inhabited

def fields (W : Name) (args : Array Expr) (x : Expr) : MetaM (Array FieldInfo) := do
  let some info := getStructureInfo? (← getEnv) W | throwError "Not a structure {W}"
  let mut fs := #[]
  for f in info.fieldNames do
    let name := W ++ f
    let p := app name (args.push x)
    let t ← inferType p
    if ← isProp t then continue
    if t.containsFVar x.fvarId! then throwError "Dependent data field {name}"
    fs := fs.push ⟨name,t,p⟩
  return fs

def pairTy (a b : Expr) := mkApp2 (mkConst ``Prod [.zero,.zero]) a b
def pairVal (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) a b x y

def nest (Γ : Ctx) (fs : Array FieldInfo) : MetaM (Expr × Expr × Expr) := do
  let mut ty := fs.back!.ty
  let mut k ← kind Γ ty
  let mut val := fs.back!.proj
  for d in fs.pop.reverse do
    k := Γ.binaryK ``Kind.pair d.ty ty (← kind Γ d.ty) k
    val := pairVal d.ty ty d.proj val
    ty := pairTy d.ty ty
  return (ty,k,val)

partial def withShapeParams (Γ : Ctx) (ty : Expr) (args vs : Array Expr)
    (body : Ctx → Array Expr → Array Expr → MetaM Unit) : MetaM Unit := do
  let .forallE n a b _ := ty | return ← body Γ args vs
  if a.isSort then
    withLocalDeclD n (Γ.all a) fun A => do
      let v := mkApp A Γ.point
      withLocalDeclD (n.appendAfter "Kind") (Γ.kindTy v) fun k =>
        withShapeParams {Γ with params:=Γ.params.push ⟨v,k,none⟩} (b.instantiate1 v)
          (args.push v) (vs ++ #[A,k]) body
  else
    withLocalDeclD n (Γ.all a) fun F => do
      let v := mkApp F Γ.point
      withShapeParams Γ (b.instantiate1 v) (args.push v) (vs.push F) body

def shape (n : Name) : MetaM Unit := do
  let info ← getConstInfo n
  withLocalDeclD `X (mkConst ``Scope) fun X =>
    withLocalDeclD `i (dom X) fun i =>
      withShapeParams ⟨X,i,#[],#[]⟩ info.type #[] #[X] fun Γ args vs => do
        let a := app n args
        withLocalDeclD `v a fun v => do
          let fs ← fields n args v
          if fs.isEmpty then throwError "No data fields in {n}"
          let (b,k,t) ← nest Γ fs
          let proj := Γ.lift (← mkLambdaFVars #[v] t)
          let tm := app ``Kind.field #[X,Γ.lift b,Γ.lift a,k,proj]
          let body ← mkLambdaFVars vs tm
          let ty ← mkForallFVars vs (Γ.kindTy a)
          addDecl (.defnDecl {
            name := tyName n
            levelParams := []
            type := ty
            value := body
            hints := .regular 1
            safety := .safe })

open Elab Command in
elab "pt_record " id:ident : command => liftTermElabM do
  let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  shape n
end ConstrainedForest.PT.Checker

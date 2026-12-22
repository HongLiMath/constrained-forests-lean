import PTSplit
set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Meta
namespace ConstrainedForest.PT.Checker
/-! Specializations of the polymorphic splitting solver are passed through an eta-expanded pair of implicit arguments. Strip off just this eta-expansion before applying the uniformity certificate. -/
def etaSplit (Γ : Ctx) (e : Expr) : Expr := e.replace fun t => do
  let .lam _ _ (.lam _ _ (.app (.app v (.bvar 1)) (.bvar 0)) _) _ := t | none
  guard (Γ.localProof v).isSome
  return v

open Elab Command in
elab "pt_split " id:ident : command => liftTermElabM do
  let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
  compile (fun Γ e => prove Γ (etaSplit Γ e)) n

set_option maxHeartbeats 0
set_option Elab.async false
pt_split Instance.Site.largeTrial
pt_split Instance.Site.discountTrial
pt_split Instance.Site.firstTry
pt_split Instance.Site.roundTry
pt_split Instance.Site.prepTrials
pt_split Instance.Site.offerGraph
pt_split Instance.Site.priceMenu
pt_split Instance.Site.offerBoth
pt_split Instance.Site.purchaseMenu
pt_split Instance.Site.prepRows
pt_split Instance.Site.testMenu
pt_split Instance.Site.stripBatch
#print axioms Rules.ConstrainedForest.Instance.Site.stripBatch
end ConstrainedForest.PT.Checker

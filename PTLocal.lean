import PTEffective
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! One invocation of the complete local procedure, before recursion. -/
open Instance BSet
set_option maxHeartbeats 0

def localStep (I : Instance) (y : I.Point) (trees : List I.Cut)
    (cut : I.PinCut) (F : I.Site → I.Vertex → I.Batch) : I.Action :=
  match I.cutSearch y trees with
  | some A => .separate (I.cutRow A)
  | none =>
    match I.chooseRegion y thresholdCF cut with
    | none => .separate (I.cutRow all)
    | some r =>
      if hz : I.f r.U = false then
        let w : I.Site := ⟨y,r,hz⟩
        (w.combine (F w)).action w
      else .separate (I.cutRow r.U)

pt_derive localStep

def decision (R : Subroutines) : Rule :=
  guarded R.trees (regional R.cuts (tryRegion (allStrips R.strip)))

def RuleCost (r : Rule) :=
  ∀ (X : Scope) (I : X.dom → Instance), Ok (kInst X) I →
    Ok ((kPoint X I).arr (kAction X I)) (fun i => r (I i))

theorem Effective.step {R : Subroutines} (h : Effective R) (hr : R.External) :
    RuleCost (decision R) := by
  intro X I hi Y f y hy
  let J := fun i => I (f i)
  have hj : Ok (kInst Y) J := hi.weaken f
  have hs : Ok ((kSite Y J).arr ((kIdx Y J).arr (kBatch Y J))) (fun i => R.strip (J i)) := by
    apply Ok.lam2
    intro Z g w hw v hv
    exact h.makeBatch hr Z _ (hj.weaken g) w hw v hv
  exact Rules.ConstrainedForest.PT.localStep Y J hj y hy
    _ (h.trees Y J hj (Map.ident Y) y hy) _ (h.cuts Y J hj (Map.ident Y) y hy) _ hs
#print axioms Effective.step
end ConstrainedForest.PT

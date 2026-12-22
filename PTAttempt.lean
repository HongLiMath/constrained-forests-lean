import PTUpdate
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A budget trial can be evaluated by keeping the latest point and taking the first successful emission. The bit bound covers every iteration, even on an infeasible budget. -/
open Instance BSet
set_option maxHeartbeats 1600000
noncomputable abbrev kForest := Shape.ConstrainedForest.Instance.Forest
noncomputable abbrev kMethods := Shape.ConstrainedForest.Instance.Methods
noncomputable abbrev kRound (X : Scope) (I : X.dom → Instance) :=
  (kPoint X I).arr (kResult X I)

namespace BudgetProjection
variable {X : Scope} {I : X.dom → Instance} {g a : X.dom → Rat} {k : X.dom → Nat}
    {s : ∀ i, (I i).Forest} {A : ∀ i, (I i).Rounder}

theorem attempt (hi : Ok (kInst X) I) (hs : Ok (kForest X I) s) (hA : Ok (kRound X I) A)
    (hg : WQ X g) (ha : WQ X a) (hk : WI X k) :
    Ok (kForest X I).opt (fun i =>
      ((I i).routine (g i) (s i) (A i)).methods.attempt (a i) (k i)) := by
  have hl := (limited hi hg ha).mul (.of_read hk)
  have hp := (FitsOn.grid hl).fn hi.2.1
  have hz : Ok (kPoint X I) (fun i => start (I i)) :=
    Rules.ConstrainedForest.PT.BudgetProjection.start X I hi
  have ht : Ok ((kPoint X I).arr (kPoint X I))
      (fun i => advance (s i) (A i) (g i) (a i)) := by
    intro Y f v hv Z g e he
    exact Rules.ConstrainedForest.PT.BudgetProjection.advance Y _ (hi.weaken f) (fun i => s (f i))
      (hs.weaken f) (fun i => A (f i)) (hA.weaken f) _ (hg.pull f) _ (ha.pull f) v hv g e he
  have ho : Ok ((kPoint X I).arr (kForest X I).seq)
      (fun i => emit (s i) (A i) (g i) (a i)) := by
    intro Y f v hv
    exact Rules.ConstrainedForest.PT.BudgetProjection.emit Y _ (hi.weaken f) _
      (hs.weaken f) _ (hA.weaken f) _ (hg.pull f) _ (ha.pull f) v hv
  have he := Trace.cost (next:=fun i => advance (s i) (A i) (g i) (a i))
    (send:=fun i => emit (s i) (A i) (g i) (a i)) hp @hz hk @ht @ho (by
      intro i j hj e
      obtain ⟨d,hd,hw⟩ := sizes (s i) (A i) (g i) (a i) j
      have hle := Nat.mul_le_mul_left (increase (I i) (g i) (a i)) hj
      exact ⟨d,hd.mono hle,(hw e).mono hle⟩)
  apply Ok.congr _ (fun i => trace (s i) (A i) (g i) (a i) (k i) (start (I i)))
  exact Ok.head he.1

theorem methods (hi : Ok (kInst X) I) (hs : Ok (kForest X I) s) (hA : Ok (kRound X I) A)
    (hg : WQ X g) : Ok (kMethods X I) (fun i => ((I i).routine (g i) (s i) (A i)).methods) := by
  refine ⟨hs,?_⟩
  change Ok ((kRat X).arr ((kNat X).arr (kForest X I).opt))
    (fun i => ((I i).routine (g i) (s i) (A i)).methods.attempt)
  apply Ok.lam2
  intro Y f a ha k hk
  exact attempt (I:=fun i => I (f i)) (s:=fun i => s (f i)) (A:=fun i => A (f i))
    (hi.weaken f) (hs.weaken f) (hA.weaken f) (hg.pull f) ha hk
end BudgetProjection

theorem solveCost (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (s : ∀ i, (I i).Forest) (hs : Ok (kForest X I) s)
    (A : ∀ i, (I i).Rounder) (hA : Ok (kRound X I) A) :
    Ok (kForest X I) (fun i => (I i).solve (s i) (A i)) :=
  Rules.ConstrainedForest.PT.outputGain X I hi _
    (BudgetProjection.methods hi hs @hA (g:=fun _ => gain) (.const _))
abbrev Rules.ConstrainedForest.Instance.solve := solveCost

def withRounder (I : Instance) (A : I.Rounder) :=
  if h : I.test all = true then some (I.solve (I.seed ((I.test_spec _).mp h)) A) else none

pt_derive withRounder

theorem Effective.run {R : Subroutines} (h : Effective R) (hr : R.External)
    (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Ok (kForest X I).opt (fun i => R.run (I i)) :=
  Rules.ConstrainedForest.PT.withRounder X I hi _ (h.round hr X I hi)

#print axioms Effective.run
end ConstrainedForest.PT

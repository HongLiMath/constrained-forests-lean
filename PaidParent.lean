import StableChoice
/-! A stable nonbinary child of a participating stable parent meets the common payment threshold. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

theorem TrialPlan.paid_parent (t : H.TrialPlan d M L a κ D) (h : H.Placed d y) (hm : H.Ready M)
    (hj : j < 48)
    (hr : H.Rates d M (H.trialBook L a D) (later L a D) κ (secondRate j) m)
    (hq : q ∈ H.trialBook L a D) (hv : v ∈ H.trialBook L a D)
    (he : q.top ∈ v.kids) (hc : H.StableChoice d M j q m) (hu : H.StableChoice d M j v m)
    (hk : 3 ≤ q.kids.length) :
    secondPower 20 ≤ earnedProb (H.trialBook L a D) q m := by
  have hn : v ≠ q := fun hq => hu.legal.strict_child he (congrArg Branch.top hq.symm)
  have hw : 2*κ ≤ secondRate j :=
    Rat.mul_le_mul_of_nonneg_left (height_kappa j) (by decide +kernel)
  have hw' : 0 ≤ secondRate j := Rat.mul_nonneg (by decide +kernel) (height_nn j)
  have hh := hr.ceiling h hm hw hv
  have hx := t.residual_count h hm hw hw' hr hv he
  have hb := TrialPlan.other_valid hr v q
  have ht := SecondRound.threshold_product j
  rw [parent_product t.regional_layout.unique hv hn]
  by_cases hf : 3 ≤ v.kids.length
  · exact Rat.le_trans ht.1
      (avoid_leaf hc.legal hk (hr _ hq).valid hh.valid hb (sp_nn _) (height_nn _)
        (hc.uses hk) hc.intact (hu.leaf hf _ he)
        (Rat.le_trans hx (hu.toStableNode.sharp h hm hj hf he)))
  · have hm' := hu.legal.many
    have h2 : v.kids.length=2 := by omega
    apply Rat.le_trans ht.2
    apply avoid_binary hc.legal hk (hr _ hq).valid hh.valid hb (sp_nn _) (height_nn _)
      (height_bounds j).2.2.2.2.2.1 (hc.uses hk) hc.intact (fun _ hx => hh.binary h2 hx)
    · intro A ha
      exact Rat.le_trans (hh.hit_bound hw' h hm q A) (hc.toStableNode.sharp h hm hj hk ha)
    · exact Rat.le_trans hx (hu.toStableNode.rough h hm he)
    · intro A ha
      exact Rat.le_trans (t.residual_hit h hm hw hw' hr hv q A)
        (hc.toStableNode.sharp h hm hj hk ha)

#print axioms TrialPlan.paid_parent
end ConstrainedForest.Instance.TrailSystem

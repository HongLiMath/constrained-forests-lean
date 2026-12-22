import ConditionalMean
/-! The contribution of the parent is removed before bounding the remaining arrival count. -/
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

namespace TrialPlan
variable (t : H.TrialPlan d M L a z D) (h : H.Placed d y) (hm : H.Ready M)
    (hw : 2*z ≤ w) (hw' : 0 ≤ w)
    (hr : H.Rates d M (H.trialBook L a D) (later L a D) z w m)
    (hv : v ∈ H.trialBook L a D)
include t h hm hw hw' hr hv

omit t h hm hw hw' hv in
theorem other_valid (v q : Branch I.n) :
    (outsideLaw (without (H.trialBook L a D) v) q m).Valid :=
  exterior_valid (fun _ hf => (hr _ (mem_without.mp hf).1).valid) _

theorem residual_count (hq : q.top ∈ v.kids) :
    (outsideLaw (without (H.trialBook L a D) v) q m).mean (fun xs => arrivals xs q.top) ≤
      (1+w)*H.reachMass d M v q.top := by
  have hh := t.without_load h hm hw hw' hr hv q (f:=fun e => ind (e.across q.top))
    (fun _ _ => ind_nonneg _)
  rw [bar_spend,←reach_debit (t.legal hv).2.1 hq,Rat.mul_add] at hh
  exact (show ∀ x b c : Rat, x+b ≤ b+c → x ≤ c by intros;grind) _ _ _ hh

theorem residual_hit (q : Branch I.n) (A : I.Cut) :
    (outsideLaw (without (H.trialBook L a D) v) q m).event (fun xs => attached xs q A) ≤
      (1+w)*H.reachMass d M q A := by
  have hb := other_valid hr v q
  exact Rat.le_trans (hb.mono (g:=fun xs => rs xs (entryAt q A)) (fun i _ => any_count i.val _))
    (t.without_upper h hm hw hw' hr hv q (fun _ _ => ind_nonneg _))

end TrialPlan
end ConstrainedForest.Instance.TrailSystem

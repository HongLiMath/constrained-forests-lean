import TrialMembers
/-! The cost of all prescribed base prices and regional capacity prices is evaluated before refinement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (z : Rat)

variable {H d M L a q z} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {W C F w : Rat} {b : I.Cut → Bool}
    {D : Branch I.n → Book I.n}
namespace TrialPlan
variable (t : H.TrialPlan d M L a z D)
include t

theorem base_total : rs (H.trialBook L a D) (H.trialBase d M (later L a D)) =
    rs L (H.trialBase d M a) := by
  rw [trialBook,region_price t.pass.after,t.pass.sum]
  apply rs_congr
  intro q hq
  cases ha : a q.top with
  | true =>
    have he : rs (D q) (H.trialBase d M (later L a D)) = base (D q) := by
      apply rs_congr
      intro r hr
      rw [trialBase,t.flag hq hr,ha,if_pos rfl]
    rw [he,(t.pass.atNode _ hq).fixed (t.pass.before.member _ hq).2.1,trialBase,ha,if_pos rfl]
  | false =>
    have he := t.same q hq ha
    have hf := t.flag hq (r:=q) (by simp [he])
    simp [he,trialBase,hf,ha]

theorem extra_total (h : H.Placed d y) (hm : H.Ready M) :
    rs (H.trialBook L a D) (fun q => H.localSpend d M q (Link.extraCost H d)) ≤ H.Jex d M := by
  rw [trialBook,region_spend t.pass.after]
  exact h.owned_bound hm t.pass.after (fun e _ => e.extra_nn H d)

theorem active_fee (hr : r ∈ H.trialBook L a D) (ha : later L a D r.top = true)
    (he : e.localAt r = true) : e.price H d = r.p ∧ e.live H d = true :=
  local_fee t.pass.after ((t.active_eq ha).mp hr) he

theorem regional_layout :
    Layout (ZeroOn (H.coarseBott d)) (Survives (border H.P (Strata.splice H.P L D)
      (later L a D)) (Strata.splice H.P L D)) H.P (H.trialBook L a D) :=
  History.regional t.pass.after _

theorem legal (hr : r ∈ H.trialBook L a D) :
    sub r.top H.P ∧ r.Legal ∧ 0 < r.p := by
  obtain ⟨hs,hl,v,hv,_,he⟩ := t.regional_layout.member _ hr
  refine ⟨hs,hl,?_⟩
  rw [he]
  exact (t.pass.after.member _ hv).2.2.pos

end TrialPlan
end ConstrainedForest.Instance.TrailSystem

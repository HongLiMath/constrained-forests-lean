import TrialBase
/-! Every edge internal to a temporary region still carries a positive original price. -/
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

theorem regional_fee (hr : r ∈ H.trialBook L a D) (he : e.localAt r = true) :
    0 < e.price H d ∧ e.ticket H d = e.price H d + e.extraCost H d := by
  have hx := rs_ge (xs:=H.trialBook L a D) (f:=fun q => ind (e.localAt q))
    (fun _ _ => ind_nonneg _) hr
  dsimp only at hx
  rw [he,ind_true] at hx
  have hy := History.regions_owner t.pass.after (later L a D) e.src e.dst
  change rs (H.trialBook L a D) (fun q => ind (e.localAt q)) =
    rs (Strata.splice H.P L D) (fun q => ind (e.localAt q)) at hy
  rw [hy] at hx
  obtain ⟨q,hq,hp⟩ := rs_pos (lt_le (by decide +kernel : (0:Rat)<1) hx)
  change 0 < ind (e.localAt q) at hp
  have ha : e.localAt q = true := by
    cases hv : e.localAt q with
    | true => rfl
    | false =>
      rw [hv,ind_false] at hp
      exact False.elim (Rat.lt_irrefl hp)
  obtain ⟨_,hb⟩ := local_fee t.pass.after hq ha
  exact ⟨of_decide_eq_true hb,by rw [Link.ticket,Link.extraCost,if_pos hb]⟩

theorem trial_nn (h : H.Placed d y) (hm : H.Ready M) (hr : r ∈ H.trialBook L a D) :
    0 ≤ H.trialBase d M (later L a D) r := by
  rw [trialBase]
  split
  next =>
    have hl := (t.legal hr).2
    exact Rat.le_trans (Rat.le_of_lt hl.2) (hl.1.weight_bound (Rat.le_of_lt hl.2)).1
  next =>
    exact rs_nonneg fun _ he => Rat.mul_nonneg (h.local_rate_nn hm _ _ he)
      (Rat.le_of_lt (t.regional_fee hr (List.mem_filter.mp he).2).1)

end TrialPlan
end ConstrainedForest.Instance.TrailSystem

import TrialArithmetic
/-! The sum of nominal charges uses the excesses before any local refinement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (z : Rat)

def kidExcess := q.p * income (H.market d M) q
def envelope (w : Rat) :=
  (1+2*z)*H.trialBase d M a q + (1+w)*H.localSpend d M q (Link.extraCost H d)

variable {H d M L a q z} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {W C F w : Rat} {b : I.Cut → Bool}
    {D : Branch I.n → Book I.n}

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hc : H.Coarse d L)
include h hm hc
theorem trial_term (a : I.Cut → Bool) (hq : q ∈ L) :
    2*H.trialBase d M a q ≤ 2*q.tax id+H.kidExcess d M q ∧
    0 ≤ H.kidExcess d M q ∧ H.kidExcess d M q ≤ Strata.cost (H.market d M) q := by
  obtain ⟨hs,hl,hp⟩ := hc.member _ hq
  have hg := h.market_ok hm
  rw [trialBase,nominal_eq hc hq]
  exact nominal_arith _ hp.pos (income_nn hg hs hl) (excess_nn hg hs hl.nonempty)
    (load_eq _ hl)

theorem nominal_bound (a : I.Cut → Bool) :
    2*rs L (H.trialBase d M a) ≤ 2*base L+rs L (H.kidExcess d M) ∧
    0 ≤ rs L (H.kidExcess d M) ∧
    rs L (H.kidExcess d M) ≤ rs L (Strata.cost (H.market d M)) := by
  refine ⟨?_,rs_nonneg (fun _ hq => (h.trial_term hm hc a hq).2.1),
    rs_mono (fun _ hq => (h.trial_term hm hc a hq).2.2)⟩
  rw [base,←rs_smul,←rs_smul,←rs_add]
  exact rs_mono (fun _ hq => (h.trial_term hm hc a hq).1)
end Placed

theorem TrialPlan.trial_base_bound (t : H.TrialPlan d M L a z D) (h : H.Placed d y) (hm : H.Ready M) :
    2*rs (H.trialBook L a D) (H.trialBase d M (later L a D)) ≤
      2*base L+rs L (Strata.cost (H.market d M)) ∧ 0 ≤ rs L (Strata.cost (H.market d M)) := by
  obtain ⟨hr,he,hf⟩ := h.nominal_bound hm t.pass.before a
  rw [t.base_total]
  exact ⟨Rat.le_trans hr (price_add Rat.le_refl hf),Rat.le_trans he hf⟩
end ConstrainedForest.Instance.TrailSystem

import SourceBase
/-! Charge ordinary links only their excess. Region links pay the full ticket price. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g

theorem ticket_split (hq : q ∈ H.sourceBook L a) (he : e ∈ H.localList d M q) :
    e.ticket H d=sourceFace (sourceFlag L a) q+H.sourcePrice d L a q e := by
  have hp := (List.mem_filter.mp he).2
  rw [sourceFace,sourcePrice]
  split
  next ha =>
    exact (g.plan.regional_fee hq hp).2.trans
      (congrArg (· + e.extraCost H d) (g.plan.active_fee hq ha hp).1)
  next => exact (Rat.zero_add _).symm

theorem source_price_nn (hq : q ∈ H.sourceBook L a) :
    Nonnegative (H.localList d M q) (H.sourcePrice d L a q) := by
  intro e he
  rw [sourcePrice]
  split
  · exact e.extra_nn H d
  · exact Rat.le_trans (Rat.le_of_lt (g.plan.regional_fee hq (List.mem_filter.mp he).2).1)
      (e.ticket_ge H d)

theorem sourceJ_eq (hq : q ∈ H.sourceBook L a) :
    sourceFace (sourceFlag L a) q+H.sourceJ d M L a q =
      H.trialBase d M (sourceFlag L a) q + H.localSpend d M q (Link.extraCost H d) := by
  rw [sourceFace,sourceJ,trialBase]
  split
  next ha =>
    rw [Branch.tax,g.source_binary hq ha,show (2:Rat)-1=1 by decide +kernel,Rat.one_mul]
    simp [localSpend,sourcePrice,ha]
  next ha =>
    rw [Rat.zero_add,nominal,←localSpend_add]
    apply rs_congr
    intro i hi
    rw [sourcePrice,if_neg ha,(g.plan.regional_fee hq (List.mem_filter.mp hi).2).2]

theorem sourceJ_all :
    H.Wzero L a+H.Jall d M L a =
      rs (H.sourceBook L a) (H.trialBase d M (sourceFlag L a)) +
      rs (H.sourceBook L a) (fun q => H.localSpend d M q (Link.extraCost H d)) := by
  rw [Wzero,Jall,←rs_add,←rs_add]
  exact rs_congr fun _ hq => g.sourceJ_eq hq

include h
theorem sourceJ_ordinary : H.Jordinary d M L a ≤ H.Jex d M := by
  apply Rat.le_trans _ (g.plan.extra_total h.placed h.ready)
  apply rs_mono
  intro q _
  split
  next ha => simp [sourceJ,localSpend,sourcePrice,ha,Rat.le_refl]
  next =>
    exact rs_nonneg fun i he => Rat.mul_nonneg (h.placed.local_rate_nn h.ready q i he)
      (i.extra_nn H d)

end Prepared
end ConstrainedForest.Instance.TrailSystem

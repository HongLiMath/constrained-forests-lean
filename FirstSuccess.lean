import FirstFunding
/-! Any preliminary node that can avoid two attachments forces withdrawal of its original branch. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
include h hi ht hn

theorem first_forces_undo (hq : q ∈ H.book d) (ha : H.firstActive d M q.top=true)
    (hr : r ∈ H.firstPlan d M q) (hg : H.twoClear d M r) :
    H.firstUndo d M N q=true := by
  have v := h.placed.first_trial h.ready
  have u := h.first_funded hi ht hq ha hr
  obtain ⟨_,_,_,hd⟩ := (h.placed.active_layout h.ready hq ha).member _ hr
  unfold FirstNode at hd
  have h100 : 100*Strata.excess (H.market d M) r.top ≤ 1 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (surplus_upper hd.bound) (by decide +kernel))
      (fp_small (by decide))
  have hm' : H.firstSources d M N r=H.labelled d M r (H.firstGraph d M r) (firstPower 14) N := by
    rw [firstSources,fillSources,firstFlags,v.flag hq hr,ha]
    rfl
  have hf := v.paid_pair h.placed h.ready (h.first_rates hi ht hn) (v.keeps_active hq ha hr)
    firstRate_bounds.1 firstRate_bounds.2.1 firstRate_bounds.2.2.1 h100 u hn hm' hg
  exact flag_iff.mpr ⟨ha,_,hr,Rat.le_trans first_reward hf⟩

end Arena
end ConstrainedForest.Instance.TrailSystem

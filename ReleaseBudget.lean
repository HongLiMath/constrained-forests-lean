import SelectedBill
/-! The total price saved by the actual deterministic large-arity
trial is at most five times kappa to the fourth times W. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal Off
theorem budget_five {W F C L A G R t v b : Rat} (hw : 0 < W)
    (hb : 0 < b) (ht : t ≤ b) (hv : 100*b ≤ v) (hs : C+L-F ≤ t*W)
    (hF : F ≤ C+R) (ha : A ≤ 4*v*W) (hr : R+G ≤ L+A) :
    G ≤ 5*v*W := by
  have := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt hw)
  have := Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt hw)
  have := Rat.mul_nonneg (Rat.le_of_lt hb) (Rat.le_of_lt hw)
  grind

namespace Instance
namespace TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {s : I.Site} {W C F T : Rat} {N : PairSolver I}

theorem Arena.release_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : Matching.Edmonds N) (hf : F ≤ C + H.largeBill d M N) :
    H.releasedValue d M N ≤ 5*ν*W :=
  budget_five hi.positive bOne_pos tolerance_bOne bOne_small
    (h.credit hi).trial hf (h.selection_budget hi (h.placed.selection_ok h.ready hn))
    (h.placed.large_bill h.ready hn)
end TrailSystem

namespace Site.Focus
open TrailSystem
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch}
    {M : Engine I} {cut : I.PinCut} {r : SplitOne} {N : PairSolver I}

theorem actual_release_bound (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader r)
    (hi : w.Listed v b) (ht : (w.trails v cut r).Ready M)
    (hy : I.Tested w.y ((w.trails v cut r).conflictPass (w.nowD v) M
      ((w.trails v cut r).book (w.nowD v)))) (hn : Matching.Edmonds N)
    (hl : w.largeTrial v M cut r N ∈ b.trials) :
    (w.trails v cut r).releasedValue (w.nowD v) M N ≤ 5*κ^4*w.W v cut := by
  rw [← nu_eq]
  exact (h.arena hm hs ht).release_budget (h.initial_bounds hm hs hi ht hy)
    hn (h.large_comparison hm hs ht hn hl)
end Site.Focus
end Instance
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Focus.actual_release_bound

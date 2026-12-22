import TrialScales
/-! Both whole-tree trials meet the same input inequalities at their respective scales. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : PairSolver I) (F : Branch I.n → Book I.n)

variable {H d M N F} {q r : Branch I.n} {y : I.Point} {s : I.Site}
    {W C J T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C J T)
include h hi
theorem common_input : H.TrialInput d M s (H.book d) W C J firstSlack := by
  have ht := (h.trial_start hi).1
  exact ⟨ht.history,hi.positive,hi.pre,Rat.le_trans ht.total
    (Rat.mul_le_mul_of_nonneg_right tolerance_first (Rat.le_of_lt hi.positive)),
    Rat.le_trans ht.root tolerance_first,Rat.le_trans ht.overhead tolerance_first⟩

theorem stable_input (hn : Matching.Edmonds N) (hf : H.LocalPlans d M F) :
    H.TrialInput d M s (H.combinedBook d M N F) W C J κ := by
  have ht := (h.trial_start hi).1
  have hp := h.placed.combined_pass h.ready hn hf
  have hz : ConstrainedForest.tolerance ≤ κ :=
    (show ∀ x y z : Rat, x+6*y ≤ z → 0 < y → x ≤ z by intros; grind)
      _ _ _ stable_room squareK_pos
  refine ⟨hp.after,hi.positive,hi.pre,?_,Rat.le_trans ht.root hz,Rat.le_trans ht.overhead hz⟩
  have he : base (H.combinedBook d M N F) = base (H.book d) := hp.base_eq
  rw [he]
  refine room_arith hi.positive ht.total (Rat.le_trans
    (h.placed.combined_error h.ready hn hf) (price_add Rat.le_refl ?_)) stable_room
  exact Rat.mul_le_mul_of_nonneg_left hi.weight (Rat.mul_nonneg (by decide +kernel)
    (Rat.le_of_lt squareK_pos))
end Arena
end ConstrainedForest.Instance.TrailSystem

#print axioms ConstrainedForest.Instance.TrailSystem.Arena.stable_input

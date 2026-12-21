import Rejection
/-! A common budget for discarded paths, exterior access, foreign
subsegments, and the two ports at every foreign crossing. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def foreignPiece (j : Key I) (p : Trail I) (q : Tile I) :=
  if H.retain d j && !H.twice d j p && H.coversTile d p q j then q.len else 0
def foreignInside (j : Key I) := rs H.G (fun p => rs (H.tiles d p) (H.foreignPiece d j p))
def outsideFund (j : Key I) := I.copySize * (H.foreignInside d j +
  4*H.groupPrice d j*H.bCount d j)
def allFunds := rs (H.groups d) (H.outsideFund d)
def waste := H.omittedCost d + H.allFunds d
variable {H d} {p : Trail I} {j : Key I} {y : I.Point}
namespace Placed
variable (h : H.Placed d y)
include h

theorem drop_bound (hj : j ∈ H.groups d) :
    χ*H.dropCost d j ≤ 2*(H.groupPrice d j*H.bCount d j) := by
  have hh := h.price_pos hj
  by_cases ht : H.retain d j = true
  · have he : H.dropCost d j = 0 := rs_eq_zero (fun _ _ => by simp [dropFee,ht])
    rw [he,Rat.mul_zero]
    exact Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (Rat.le_of_lt hh) b_count_nn)
  · apply drop_by_count (m:=H.mCount d j) chi_pos hh b_count_nn
      (fun he => ht (decide_eq_true he))
    unfold dropCost mCount
    rw [← rs_smul]
    apply rs_mono
    intro p hp
    cases he : H.twice d j p with
    | false => simp [dropFee,he,Rat.le_refl]
    | true =>
      have ho := (twice_iff.mp he).1
      have hu := Rat.le_trans (h.own_band hp hj ho).2 (Rat.mul_le_mul_of_nonneg_left
        (h.own_bounds hp hj ho).2.1 (by decide +kernel))
      rw [ind_true,Rat.mul_one,dropFee,he,if_pos (by simp [ht])]
      exact hu

theorem total_drops : χ*H.allDrops d ≤ 2*H.allBorders d := by
  have he := rs_mono (xs:=H.groups d) (fun _ hj => h.drop_bound hj)
  rw [rs_smul,rs_smul] at he
  unfold allDrops allBorders
  rw [← Rat.mul_assoc,Rat.mul_comm χ,Rat.mul_assoc,
    ← Rat.mul_assoc (2:Rat),Rat.mul_comm (2:Rat) I.copySize,Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt I.copy_pos)

theorem interior_piece (hp : p ∈ H.G) (j : Key I) :
    rs (H.tiles d p) (H.foreignPiece d j p) ≤ H.foreignTotal d p j + H.manyFee d j p := by
  by_cases ho : H.own d j p = true
  · have he : H.foreignTotal d p j = 0 := rs_eq_zero (fun _ _ => by simp [foreignLen,ho])
    rw [he,Rat.zero_add]
    cases ht : H.twice d j p with
    | true =>
      have hz : rs (H.tiles d p) (H.foreignPiece d j p) = 0 :=
        rs_eq_zero (fun _ _ => by simp [foreignPiece,ht])
      rw [hz]
      exact many_nn
    | false =>
      rw [manyFee,if_pos (by simp [ho,ht]),← h.tiles_length hp]
      apply rs_mono
      intro q hq
      unfold foreignPiece
      split
      · exact Rat.le_refl
      · exact h.tile_len hp hq
  · have hm : H.manyFee d j p = 0 := by simp [manyFee,ho]
    rw [hm,Rat.add_zero]
    apply rs_mono
    intro q hq
    unfold foreignPiece
    split
    next hc =>
      have hh := (Bool.and_eq_true _ _).mp hc
      rw [foreignLen,if_neg ho,if_pos hh.2]
      exact Rat.le_refl
    · exact (h.foreign_nonneg hp hq j).1

theorem interior_sum : I.copySize * rs (H.groups d) (H.foreignInside d) ≤
    H.allForeign d + H.allMany d := by
  unfold allForeign allMany foreignInside manyCost
  rw [← Rat.mul_add,rs_swap H.G (H.groups d)]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt I.copy_pos)
  rw [← rs_add]
  apply rs_mono
  intro j _
  rw [← rs_add]
  exact rs_mono (fun _ hp => h.interior_piece hp j)

theorem fund_sum : H.allFunds d ≤ H.allForeign d + H.allMany d + 4*H.allBorders d := by
  have he : H.allFunds d = I.copySize * rs (H.groups d) (H.foreignInside d) + 4*H.allBorders d := by
    unfold allFunds outsideFund allBorders
    simp only [Rat.mul_assoc,rs_smul,rs_add,Rat.mul_add]
    exact (show ∀ a b c : Rat, a*b+a*(4*c) = a*b+4*(a*c) by intros; grind) _ _ _
  rw [he]
  exact Rat.add_le_add_right.mpr h.interior_sum
end Placed
end ConstrainedForest.Instance.TrailSystem

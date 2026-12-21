import BorderSum
/-! The group test, before and after discarding expensive interfaces.
Counts here are in copies, all of equal capacity. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

theorem chi_pos : 0 < χ := hp_pos _
theorem chi_le_one : χ ≤ 1 :=
  Rat.le_trans (hp_anti (Nat.zero_le (10*L₂))) (by decide +kernel)

theorem failed_test {m b x : Rat} (hx : 0 < x) (hb : 0 ≤ b)
    (hf : ¬(0 < m ∧ b ≤ x*m)) : x*m ≤ b := by
  by_cases hm : 0 < m
  · exact Rat.le_of_lt (Rat.not_le.mp (fun he => hf ⟨hm,he⟩))
  have := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp hm) (Rat.le_of_lt hx)
  rw [Rat.mul_zero] at this
  exact Rat.le_trans this hb

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def countAt (j : Key I) (p : Trail I) := H.crossCount d j p (H.cutoff d j)
def twice (j : Key I) (p : Trail I) := H.own d j p && decide (H.countAt d j p = 2)
def manyFee (j : Key I) (p : Trail I) :=
  if H.own d j p && !H.twice d j p then H.pathCost p else 0
def borderCount (j : Key I) (p : Trail I) := if H.twice d j p then 0 else H.countAt d j p
def mCount (j : Key I) := rs H.G (fun p => ind (H.twice d j p))
def bCount (j : Key I) := rs H.G (H.borderCount d j)
def manyCost (j : Key I) := rs H.G (H.manyFee d j)
def retain (j : Key I) := decide (0 < H.mCount d j ∧ H.bCount d j ≤ χ*H.mCount d j)
def retained := (H.groups d).filter (H.retain d)
def green (j : Key I) (p : Trail I) := H.retain d j && H.twice d j p
def anyGreen (p : Trail I) := (H.groups d).any (fun j => H.green d j p)
def mGreen (j : Key I) := I.copySize * H.mCount d j
def bGreen (j : Key I) := I.copySize * H.bCount d j
def dropFee (j : Key I) (p : Trail I) :=
  if !H.retain d j && H.twice d j p then H.pathCost p else 0
def dropCost (j : Key I) := rs H.G (H.dropFee d j)

variable {H d} {p : Trail I} {j : Key I}
theorem twice_iff : H.twice d j p = true ↔ H.own d j p = true ∧ H.countAt d j p = 2 := by
  simp [twice]
theorem green_iff : H.green d j p = true ↔
    H.retain d j = true ∧ H.own d j p = true ∧ H.countAt d j p = 2 := by
  rw [green,Bool.and_eq_true,twice_iff]
theorem retained_iff : j ∈ H.retained d ↔ j ∈ H.groups d ∧ H.retain d j = true :=
  List.mem_filter
theorem many_nn : 0 ≤ H.manyFee d j p := by
  unfold manyFee; split
  · exact I.trail_nn _ _
  · exact Rat.le_refl
theorem drop_nn : 0 ≤ H.dropFee d j p := by
  unfold dropFee; split
  · exact I.trail_nn _ _
  · exact Rat.le_refl
theorem many_cost_nn : 0 ≤ H.manyCost d j := rs_nonneg (fun _ _ => many_nn)
theorem b_count_nn : 0 ≤ H.bCount d j := by
  apply rs_nonneg
  intro p _
  unfold borderCount
  split
  · exact Rat.le_refl
  · exact count_nn
theorem m_count_nn : 0 ≤ H.mCount d j := rs_nonneg (fun _ _ => ind_nonneg _)

theorem retained_bounds (hj : j ∈ H.retained d) :
    0 < H.mGreen d j ∧ H.bGreen d j ≤ χ*H.mGreen d j := by
  obtain ⟨hm,hb⟩ := of_decide_eq_true (retained_iff.mp hj).2
  refine ⟨Rat.mul_pos I.copy_pos hm,?_⟩
  unfold bGreen mGreen
  rw [← Rat.mul_assoc,Rat.mul_comm χ, Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt I.copy_pos)

theorem charge_eq (H : I.TrailSystem) (d : Table I.n) (j : Key I) (p : Trail I) :
    H.chargeAt d j p (H.cutoff d j) =
    H.manyFee d j p + H.groupPrice d j * H.borderCount d j p := by
  change (if H.own d j p then excessBill _ _ (H.countAt d j p) else _ * H.countAt d j p) = _
  unfold manyFee borderCount twice excessBill
  by_cases he : H.countAt d j p = 2 <;> cases ho : H.own d j p <;> simp [he]

theorem test_bill_eq (H : I.TrailSystem) (d : Table I.n) (j : Key I) :
    H.testBill d j = H.manyCost d j + H.groupPrice d j * H.bCount d j := by
  unfold testBill objective manyCost bCount
  rw [← rs_smul,← rs_add]
  exact rs_congr (fun p _ => H.charge_eq d j p)
end Instance.TrailSystem
end ConstrainedForest

import Retained
/-! Every price outside the green paths is accounted for as an
initial rejection, a failed crossing test, or a dropped group. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

theorem drop_by_count {x m b p c : Rat} (hx : 0 < x) (hp : 0 < p) (hb : 0 ≤ b)
    (ht : ¬(0 < m ∧ b ≤ x*m)) (hc : c ≤ 2*p*m) : x*c ≤ 2*(p*b) := by
  have hq := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt hx)
  have := Rat.mul_le_mul_of_nonneg_left (failed_test hx hb ht) (Rat.le_of_lt hp)
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def omittedFee (p : Trail I) := if H.anyGreen d p then 0 else H.pathCost p
def omittedCost := I.copySize * rs H.G (H.omittedFee d)
def allDrops := I.copySize * rs (H.groups d) (H.dropCost d)
def allMany := I.copySize * rs (H.groups d) (H.manyCost d)
def allBorders := I.copySize * rs (H.groups d) (fun j => H.groupPrice d j * H.bCount d j)

variable {H d} {p : Trail I} {j : Key I} {y : I.Point}
theorem bill_split : H.allBill d = H.allMany d + H.allBorders d := by
  unfold allBill allMany allBorders
  rw [← Rat.mul_add,← rs_add]
  exact congrArg _ (rs_congr (fun j _ => H.test_bill_eq d j))
theorem many_total_nn : 0 ≤ H.allMany d :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg (fun _ _ => many_cost_nn))
theorem drops_total_nn : 0 ≤ H.allDrops d :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg (fun _ _ => rs_nonneg (fun _ _ => drop_nn)))
theorem omitted_nn : 0 ≤ H.omittedCost d := by
  apply Rat.mul_nonneg (Rat.le_of_lt I.copy_pos)
  apply rs_nonneg
  intro p _
  unfold omittedFee; split
  · exact Rat.le_refl
  · exact I.trail_nn _ _
theorem aside_nn : 0 ≤ H.asideCost d := by
  apply Rat.mul_nonneg (Rat.le_of_lt I.copy_pos)
  apply rs_nonneg
  intro p _
  split
  · exact Rat.le_refl
  · exact I.trail_nn _ _
theorem mass_nn : 0 ≤ H.massCost :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg (fun _ _ => I.trail_nn _ _))

namespace Priced
variable (h : H.Priced d)
include h
theorem borders_nn : 0 ≤ H.allBorders d :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg (fun _ hj =>
    Rat.mul_nonneg (Rat.le_of_lt (h.price_pos hj)) b_count_nn))
theorem bill_total_nn : 0 ≤ H.allBill d := by
  rw [bill_split]; exact Rat.add_nonneg many_total_nn h.borders_nn
theorem omitted_one (hp : p ∈ H.G) :
    H.omittedFee d p ≤ (if H.candidate d p then 0 else H.pathCost p) +
      rs (H.groups d) (fun j => H.manyFee d j p + H.dropFee d j p) := by
  have hn : ∀ j ∈ H.groups d, 0 ≤ H.manyFee d j p + H.dropFee d j p :=
    fun _ _ => Rat.add_nonneg many_nn drop_nn
  by_cases hc : H.candidate d p = true
  · rw [if_pos hc,Rat.zero_add,omittedFee]
    split
    · exact rs_nonneg hn
    next hg =>
      obtain ⟨j,hj,ho⟩ := h.own_exists hp hc
      have hu : H.green d j p ≠ true :=
        fun hv => hg (List.any_eq_true.mpr ⟨j,hj,hv⟩)
      have he : H.manyFee d j p + H.dropFee d j p = H.pathCost p := by
        unfold green at hu
        unfold manyFee dropFee
        cases ht : H.twice d j p <;> cases hr : H.retain d j <;> simp [ht,hr,ho] at hu ⊢
      exact he ▸ rs_ge hn hj
  · have he : H.anyGreen d p ≠ true := by
      intro hz
      obtain ⟨_,_,hg⟩ := List.any_eq_true.mp hz
      exact hc (own_iff.mp (green_iff.mp hg).2.1).1
    rw [if_neg hc,omittedFee,if_neg he]
    exact (show ∀ x z : Rat, 0 ≤ z → x ≤ x+z by intros; grind) _ _ (rs_nonneg hn)
theorem omitted_bound : H.omittedCost d ≤ H.asideCost d + (H.allMany d + H.allDrops d) := by
  have he := rs_mono (xs:=H.G) (fun _ hp => h.omitted_one hp)
  rw [rs_add,rs_swap] at he
  simp only [rs_add] at he
  unfold omittedCost asideCost allMany allDrops manyCost dropCost
  rw [← Rat.mul_add,← Rat.mul_add]
  exact Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt I.copy_pos)
end Priced
end Instance.TrailSystem
end ConstrainedForest

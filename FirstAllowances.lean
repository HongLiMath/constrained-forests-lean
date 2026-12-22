import LabelPromises
/-! The first-pass labels have probability H^(-14), with loss bounded by 3 H^(-8). -/
set_option autoImplicit false
namespace ConstrainedForest
open Instance.TrailSystem
def firstRate := 3*firstPower 8

theorem fp_4 {i j : Nat} (h : i < j) : 4*firstPower j ≤ firstPower i :=
  (show ∀ a b : Rat, 0 ≤ a → 100*a ≤ b → 4*a ≤ b by intros; grind)
    _ _ (fp_nn _) (fp_bound h)

theorem firstRate_bounds : 2*firstSlack ≤ firstRate ∧ 0 ≤ firstRate ∧ 100*firstRate ≤ 1 ∧
    firstRate ≤ 1/2 ∧ firstRate ≤ 1 :=
  (show ∀ a b : Rat, a ≤ b → 0 ≤ b → 10000*b ≤ 1 →
    2*a ≤ 3*b ∧ 0 ≤ 3*b ∧ 100*(3*b) ≤ 1 ∧ 3*b ≤ 1/2 ∧ 3*b ≤ 1 by intros; grind)
    _ _ (fp_anti (show 8 ≤ 100 by decide)) (fp_nn _) (fp_tiny (by decide))

theorem first_sets_eq :
    2*(2*(arityLimit:Rat)*(arityLimit:Rat)*firstPower 14) = 4*firstPower 12 := by
  rw [Rat.mul_assoc _ (arityLimit:Rat) (firstPower 14),fp_cancel 13,
    Rat.mul_assoc 2 _ (firstPower 13),fp_cancel 12,←Rat.mul_assoc]
  rw [show (2:Rat)*2=4 by decide +kernel]

theorem first_scale : PrescriptionScale arityLimit (firstPower 6) (firstPower 8)
    (firstPower 10) (firstPower 5) (firstPower 14) firstRate := by
  refine ⟨?_,fp_nn _,?_,firstRate_bounds.2.2.2.1,?_,fp_pos _,?_,?_⟩
  · exact Rat.le_trans (fp_anti (show 0 ≤ 6 by decide)) (by rw [fp_zero]; exact Rat.le_refl)
  · exact Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (2:Rat) ≤ 3) (fp_nn _)
  · exact Rat.le_trans (fp_anti (show 0 ≤ 10 by decide)) (by rw [fp_zero]; exact Rat.le_refl)
  · rw [first_sets_eq]; exact fp_4 (by decide)
  · rw [first_sets_eq,Rat.mul_assoc,Rat.mul_comm (firstPower 12),fp_cancel 11]
    exact fp_4 (by decide)

theorem first_reward : firstPower 15 ≤ firstPower 14/4 := by
  apply Rat.le_of_mul_le_mul_right _ (by decide +kernel : (0:Rat)<4)
  rw [Rat.div_mul_cancel (by decide +kernel),Rat.mul_comm]
  exact fp_4 (by decide)
end ConstrainedForest

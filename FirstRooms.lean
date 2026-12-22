import FirstPowers
/-! Numeric budget for the density perturbation and the final arity reduction. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem first_density_room :
    firstSlack+(arityLimit:Rat)*firstPower 10 ≤ firstPower 8 := by
  rw [fp_cancel 9]
  exact (show ∀ a b c : Rat, a ≤ b → 0 ≤ b → 10000*b ≤ c → a+b ≤ c by intros; grind)
    _ _ _ (fp_anti (show 9 ≤ 100 by decide)) (fp_nn _) (fp_gap (by decide))

theorem first_density_budget :
    (arityLimit:Rat)*firstSlack+(arityLimit:Rat)*(2*firstPower 8) ≤ firstPower 6 := by
  rw [show firstSlack = firstPower 100 from rfl,fp_cancel 99,Rat.mul_comm 2,← Rat.mul_assoc,fp_cancel 7]
  exact (show ∀ a b c : Rat, a ≤ b → 0 ≤ b → 10000*b ≤ c → a+b*2 ≤ c by intros; grind)
    _ _ _ (fp_anti (by decide)) (fp_nn _) (fp_gap (by decide))

theorem fp_bound {i j : Nat} (h : i < j) : 100*firstPower j ≤ firstPower i :=
  (show ∀ a b : Rat, 0 ≤ b → 10000*b ≤ a → 100*b ≤ a by intros; grind)
    _ _ (fp_nn j) (fp_gap h)
theorem fp_small {j : Nat} (h : 0 < j) : 100*firstPower j ≤ 1 := by
  simpa only [fp_zero] using fp_bound h

theorem first_light_bound {k : Nat} (hk : k ≤ arityLimit) :
    (k:Rat)*((k:Rat)*firstPower 5) ≤ firstPower 3 := by
  have hi := Rat.natCast_le_natCast.mpr hk
  have h1 := Rat.mul_le_mul_of_nonneg_right hi (fp_nn 5)
  rw [fp_cancel 4] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right hi (fp_nn 4)
  rw [fp_cancel 3] at h2
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 Rat.natCast_nonneg) h2

theorem first_final_square : 3*firstPower 3 ≤ squareK :=
  (show ∀ a b c : Rat, 0 ≤ a → a ≤ b → 10000*b ≤ c → 3*a ≤ c by intros; grind)
    _ _ _ (fp_nn _) (fp_anti (by decide)) fp_square
end ConstrainedForest

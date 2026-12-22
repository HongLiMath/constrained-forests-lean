import TrialInput
/-! Slack after all first-pass insertions is below the stable-pass input tolerance. -/
set_option autoImplicit false
namespace ConstrainedForest
def firstSlack := halfPow (100*R₀)
theorem firstSlack_eq : firstSlack = bOne^100 := by
  rw [firstSlack,bOne,Nat.mul_comm,hp_mul]
theorem firstSlack_pos : 0 < firstSlack := hp_pos _
theorem kappa_pos : 0 < κ := hp_pos _
theorem kappa_xi : κ ≤ ξ :=
  hp_anti (by decide +kernel : 220000 ≤ 100*(220000+1440))
theorem tolerance_first : tolerance ≤ firstSlack :=
  hp_anti (show 100*R₀ ≤ 300*R₀ by omega)
theorem first_square : firstSlack ≤ squareK :=
  hp_anti (show 100*(220000+1440)*2 ≤ 100*R₀ by decide +kernel)
theorem kappa_gap : 100*squareK ≤ κ := by
  have he : 100*κ ≤ 1 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left kappa_xi (by decide +kernel)) xi_bound
  have hx := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt kappa_pos)
  have eq : squareK = κ*κ := by rw [squareK,Nat.mul_two,hp_add]; rfl
  rw [Rat.one_mul,Rat.mul_assoc,← eq] at hx
  exact hx

theorem stable_room : tolerance+6*squareK ≤ κ :=
  (show ∀ x y z : Rat, x ≤ y → 0 < y → 100*y ≤ z → x+6*y ≤ z by intros; grind)
    _ _ _ (Rat.le_trans tolerance_first first_square) squareK_pos kappa_gap

theorem room_arith {a b c g h e w t x z : Rat}
    (he : 0 < w) (ha : a+b+c+g+h ≤ t*w)
    (hb : e ≤ a+2*x*(3*w)) (hz : t+6*x ≤ z) :
    e+b+c+g+h ≤ z*w := by
  have := Rat.mul_le_mul_of_nonneg_right hz (Rat.le_of_lt he)
  grind
end ConstrainedForest

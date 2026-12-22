import SourceBook
/-! Powers of u used in the prepared hierarchy and the simultaneous tree estimates. -/
set_option autoImplicit false
namespace ConstrainedForest
def uPower (i : Nat) := halfPow (2200*i)
theorem up_eq (i : Nat) : uPower i = unitCF^i := hp_mul _ _
theorem up_zero : uPower 0 = 1 := by rw [up_eq,Rat.pow_zero]
theorem up_one : uPower 1 = unitCF := by rw [up_eq,Rat.pow_one]
theorem up_xi : uPower 100=ξ := by rw [up_eq,xi_eq]
theorem up_pos (i : Nat) : 0 < uPower i := hp_pos _
theorem up_nn (i : Nat) : 0 ≤ uPower i := Rat.le_of_lt (up_pos _)
theorem up_add (i j : Nat) : uPower (i+j) = uPower i*uPower j := by
  unfold uPower; rw [Nat.mul_add,hp_add]
theorem up_anti {i j : Nat} (h : i ≤ j) : uPower j ≤ uPower i :=
  hp_anti (Nat.mul_le_mul_left _ h)
theorem up_gap {i j : Nat} (h : i < j) : 1000000000*uPower j ≤ uPower i := by
  have hx : 1000000000*halfPow 30 ≤ 1 := by decide +kernel
  have hh := Rat.mul_le_mul_of_nonneg_right hx (up_nn i)
  rw [Rat.one_mul,Rat.mul_assoc,uPower,←hp_add] at hh
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 30+2200*i ≤ 2200*j by omega)) (by decide +kernel)) hh
theorem up_tiny {j : Nat} (h : 0 < j) : 1000000000*uPower j ≤ 1 := by
  rw [←up_zero]
  exact up_gap h

theorem up_small {j : Nat} (h : 0 < j) : uPower j < 1 :=
  (show ∀ x : Rat, 1000000000*x ≤ 1 → x < 1 by intros;grind) _ (up_tiny h)

open Instance.TrailSystem

theorem slack_bounds : ξ ≤ sourceSlack ∧ 0 < sourceSlack ∧ 2*sourceSlack ≤ uPower 90 ∧
    sourceSlack ≤ uPower 90 ∧ 11*sourceSlack ≤ uPower 85 ∧ 2*sourceSlack ≤ 1 ∧ sourceSlack < 1 :=
  (show ∀ x y z : Rat, 0 < x → 1000000000*x ≤ y → y ≤ z → y < 1 →
    x ≤ 8*x ∧ 0 < 8*x ∧ 2*(8*x) ≤ y ∧ 8*x ≤ y ∧ 11*(8*x) ≤ z ∧ 2*(8*x) ≤ 1 ∧ 8*x < 1
     by intros;grind) ξ (uPower 90) (uPower 85) xi_pos
    (by rw [←up_xi]; exact up_gap (by decide)) (up_anti (by decide))
    (up_small (by decide))
end ConstrainedForest

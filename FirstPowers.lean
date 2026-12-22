import DensityLayout
/-! Powers of the inverse arity limit. All comparisons operate on exponents. -/
set_option autoImplicit false
namespace ConstrainedForest
def firstPower (j : Nat) := halfPow (j*R₀)
theorem fp_zero : firstPower 0 = 1 := by rw [firstPower,Nat.zero_mul,halfPow,Rat.pow_zero]
theorem fp_one : firstPower 1 = bOne := by rw [firstPower,Nat.one_mul,bOne]
theorem fp_pos (j : Nat) : 0 < firstPower j := hp_pos _
theorem fp_nn (j : Nat) : 0 ≤ firstPower j := Rat.le_of_lt (fp_pos _)
theorem fp_add (i j : Nat) : firstPower (i+j) = firstPower i * firstPower j := by
  unfold firstPower
  rw [Nat.add_mul,hp_add]
theorem fp_anti {i j : Nat} (h : i ≤ j) : firstPower j ≤ firstPower i :=
  hp_anti (Nat.mul_le_mul_right _ h)
theorem fp_cancel (j : Nat) : (arityLimit:Rat)*firstPower (j+1) = firstPower j := by
  rw [Nat.add_comm,fp_add,fp_one,←Rat.mul_assoc,arityLimit_eq,Rat.one_mul]
theorem fp_gap {i j : Nat} (h : i < j) : 10000*firstPower j ≤ firstPower i := by
  have hx : 10000*bOne ≤ 1 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (hp_anti (show 14 ≤ R₀ by decide +kernel))
        (by decide +kernel : (0:Rat) ≤ 10000)) (by decide +kernel)
  have hh := Rat.mul_le_mul_of_nonneg_right hx (fp_nn i)
  rw [Rat.one_mul,Rat.mul_assoc,← fp_one,←fp_add] at hh
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (fp_anti (show 1+i ≤ j by omega)) (by decide +kernel)) hh
theorem fp_tiny {j : Nat} (h : 0 < j) : 10000*firstPower j ≤ 1 := by
  simpa only [fp_zero] using fp_gap h
theorem fp_square : 10000*firstPower 1 ≤ squareK := by
  have hh : 10000*halfPow 14 ≤ 1 := by decide +kernel
  have ht := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt squareK_pos)
  rw [Rat.one_mul,Rat.mul_assoc,squareK,← hp_add] at ht
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 14+100*(220000+1440)*2 ≤ 1*R₀ by decide +kernel))
    (by decide +kernel)) ht
end ConstrainedForest

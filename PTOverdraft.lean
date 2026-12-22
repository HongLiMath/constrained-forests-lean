import PTEventGrid
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! To give the attempt function a total running-time bound, also treat negative budgets. Only nonnegative ones are used on actual instances. -/
namespace BudgetProjection
set_option maxHeartbeats 1200000
variable (I : Instance) (z : I.Point) {b : Rat}

theorem nonnegative (t : Rat) : 0 ≤ I.usage z t :=
  rs_nonneg (xs:=List.finRange I.m) (f:=fun e => I.price e*I.shifted z t e)
    (fun e _ => Rat.mul_nonneg (I.nonneg e) (box_bounds _).1)

theorem beyond {t : Rat} (h : topValue (I.breakpoints z) ≤ t) : I.usage z t = 0 := by
  unfold Instance.usage
  rw [Instance.weight_rs]
  apply rs_eq_zero
  intro e _
  by_cases hc : I.price e = 0
  · rw [hc,Rat.zero_mul]
  have he := Rat.le_trans ((top_spec _).2 _ (I.break_low z e)) h
  have hh := Rat.mul_le_mul_of_nonneg_right he (I.nonneg e)
  rw [Rat.div_mul_cancel hc] at hh
  unfold Instance.shifted
  rw [box_zero (by grind : z e - t*I.price e ≤ 0),Rat.mul_zero]

theorem negative_bracket (hb : b < 0) (s : List Rat) {l r : Rat} (hl : l ≤ r) :
    (narrow (I.usage z) b s l r).1 ≤ r ∧ (narrow (I.usage z) b s l r).2 = r := by
  induction s generalizing l with
  | nil => exact ⟨hl,rfl⟩
  | cons t s ih =>
    rw [narrow,if_pos (show b < I.usage z t by have := nonnegative I z t; grind)]
    split
    next h => exact ih (Rat.le_of_lt h.2)
    exact ih hl

theorem exceed {a l r : Rat} (ha : 1 ≤ a) (h : l ≤ r) : r ≤ blend l r a := by
  have hv := Rat.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ r-l by grind)
  unfold blend
  grind

theorem negative (hb : b < 0) : I.usage z (I.multiplier b z) = 0 := by
  let r := topValue (I.breakpoints z)
  let v := narrow (I.usage z) b (I.breakpoints z) 0 r
  have hv : v.1 ≤ r ∧ v.2 = r := negative_bracket I z hb _ (top_spec _).1
  rw [Instance.multiplier,if_neg (Rat.not_le.mpr
    (show b < I.usage z 0 by have := nonnegative I z 0; grind))]
  change I.usage z (blend v.1 v.2 ((I.usage z v.1-b)/(I.usage z v.1-I.usage z v.2)))=0
  rw [hv.2,show I.usage z r=0 from I.top_zero z,show I.usage z v.1-0=I.usage z v.1 by grind]
  by_cases he : I.usage z v.1 = 0
  · rw [he,Rat.div_def,Rat.inv_zero,Rat.mul_zero]
    rw [show blend v.1 r 0=v.1 by unfold blend; grind]
    exact he
  have hx : 0 < I.usage z v.1 := by have := nonnegative I z v.1; grind
  apply beyond I z
  apply exceed _ hv.1
  apply Rat.le_of_mul_le_mul_right _ hx
  rw [Rat.div_mul_cancel he,Rat.one_mul]
  grind

theorem possibilities (b : Rat) :
    I.multiplier b z=0 ∨ I.usage z (I.multiplier b z)=b ∨ I.usage z (I.multiplier b z)=0 := by
  rcases (show b < 0 ∨ 0 ≤ b by grind) with hb|hb
  · exact Or.inr (Or.inr (negative I z hb))
  exact (I.multiplier_spec z hb).2.2.imp_right Or.inl
end BudgetProjection
end ConstrainedForest.PT

import PhaseDrop
/-! The total surcharge seen at a regular or a buffered core. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding

def endFactor := halfPow (7*B₀)
theorem endFactor_pos : 0 < endFactor := hp_pos _
theorem dyadic_lt {a b : Int} (h : twoZ a < twoZ b) : a < b := by
  apply Classical.byContradiction
  intro he
  exact Rat.not_lt.mpr (twoZ_mono (by omega)) h

variable {q : Phase} {xs : List Rat} {t a : Rat} {j : Int}

theorem GridPrices.surcharge (h : GridPrices q xs) (t : Rat) :
    primitive xs t ≤ t + 2 * rs (xs.filter fun p => decide (p ≤ 16*t)) id := by
  rw [primitive,rs_filter,← rs_smul,← rs_smul]
  apply Rat.add_le_add_left.mpr
  apply rs_mono
  intro p hp
  have nn := Rat.le_of_lt (h.price _ hp).pos
  have hh := band_width p
  have he := (clip_range (band_position nn).2.1 t).2
  by_cases ht : p ≤ 16*t
  · simp only [decide_eq_true ht,ind_true,Rat.one_mul,id_eq]; grind
  · rw [clip_zero _ (show t ≤ p/16 by grind)]
    simp [ht]; exact Rat.le_refl

theorem regular_factor {s : Nat} (h : L₂ < s)
    (ht : t ≤ twoZ (j+14-(s:Int))) (ha : twoZ j ≤ 4*a)
    {x : Rat} (hx : x ≤ t + 2 * (twoZ (j+20-8*(B₀:Int)) + twoZ (j+2-2*(L₂:Int)))) :
    x ≤ endFactor*a := by
  let k := j-7*(B₀:Int)-5
  have h1 : 30 ≤ B₀ := by decide +kernel
  have h2 : 8*B₀ ≤ L₂ := by decide +kernel
  have hm := Rat.le_trans ht (twoZ_mono (j:=k) (by unfold k; omega))
  have hn := twoZ_mono (i:=j+20-8*(B₀:Int)) (j:=k) (by unfold k; omega)
  have hl := twoZ_mono (i:=j+2-2*(L₂:Int)) (j:=k) (by unfold k; omega)
  have hc : x ≤ 8*twoZ k :=
    (show ∀ t x u v z : Rat, 0 < z → t ≤ z → u ≤ z → v ≤ z → x ≤ t+2*(u+v) → x ≤ 8*z
     by intros; grind) _ _ _ _ _ (twoZ_pos k) hm hn hl hx
  have hf := Rat.mul_le_mul_of_nonneg_left ha (Rat.le_of_lt endFactor_pos)
  rw [show ∀ u v : Rat, u*(4*v) = 4*(u*v) by intros; grind] at hf
  have hr : endFactor * twoZ j = 4*(8*twoZ k) := by
    rw [endFactor,← twoZ_half,← twoZ_add,show -((7*B₀:Nat):Int)+j = 5+k by unfold k; omega,
      twoZ_add,show twoZ 5 = 32 by decide +kernel]
    exact (show ∀ y : Rat, 32*y=4*(8*y) by intros; grind) _
  rw [hr] at hf
  exact Rat.le_trans hc (Rat.le_of_mul_le_mul_left hf (by decide +kernel))

theorem GridPrices.small_regular (h : GridPrices q xs) (hr : buffer q j = false)
    (ht : t ≤ twoZ (j+14-(resolution q j:Int))) (ha : twoZ j ≤ 4*a) :
    primitive xs t ≤ endFactor*a := by
  apply regular_factor (regular_case hr).2.1 ht ha
  apply Rat.le_trans (h.surcharge t)
  apply Rat.add_le_add_left.mpr
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply density_series (h.filtered _) hr
  intro p hp
  obtain ⟨hx,hy⟩ := List.mem_filter.mp hp
  have hs := Rat.mul_le_mul_of_nonneg_left ht (show (0:Rat) ≤ 16 by decide +kernel)
  rw [← show twoZ 4 = 16 by decide +kernel,← twoZ_add] at hs
  have hd := dyadic_lt (lt_le (h.price p hx).data.range.1 (Rat.le_trans (of_decide_eq_true hy) hs))
  omega

theorem buffer_factor : densityCap*(4*χ) ≤ endFactor := by
  rw [densityCap,χ,← twoZ_half,← show twoZ 2 = 4 by decide +kernel,
    ← twoZ_add,← twoZ_add,endFactor,← twoZ_half]
  apply twoZ_mono; decide +kernel

theorem GridPrices.small_buffer (h : GridPrices q xs) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : t ≤ 4*χ*a) : primitive xs t ≤ endFactor*a := by
  apply Rat.le_trans (h.primitive_bound ht)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt cap_pos))
  rw [← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right buffer_factor ha
end ConstrainedForest.Rounding

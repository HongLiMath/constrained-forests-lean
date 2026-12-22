import ExcessCharge
/-! Control the whole cumulative rounded surcharge by a monotone
comparison with the chosen microprices. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding

namespace Rounding.GridPrices
variable {q : Phase} {xs : List Rat} (h : GridPrices q xs) {x y : Rat}
include h
theorem premium_jump (hy : y ∈ xs) (he : x < y) :
    premium xs x + 2*y ≤ premium xs y := by
  have hh : ∀ p ∈ xs, 0 ≤ tranche p y - tranche p x := by
    intro p hp
    have := (h.price _ hp).pos
    unfold tranche
    split <;> split <;> grind
  have hw := rs_ge hh hy
  rw [rs_sub,tranche,if_pos Rat.le_refl,tranche,if_neg (Rat.not_le.mpr he)] at hw
  unfold premium
  grind

theorem premium_bounds (hx : 0 ≤ x) :
    0 ≤ premium xs x ∧ premium xs x ≤ 8*crowded*x := by
  have hn := h.premium_mono _ _ Rat.le_refl hx
  rw [h.premium_zero] at hn
  refine ⟨hn,?_⟩
  let g := fun p => decide (p ≤ x)
  have he := (h.filtered g).prefix hx (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  have hw : premium xs x = 2*rs (xs.filter g) id := by
    rw [premium,rs_filter,← rs_smul]
    apply rs_congr
    intro p _
    by_cases ht : p ≤ x <;> simp [tranche,g,ht]
  rw [hw]
  grind
end Rounding.GridPrices

theorem micro_leap {r s y g : Rat} (hg : 0 < g) (hs : 11000*g ≤ 1)
    (he : (1+g)*r ≤ s) (hr : r < s) (hy : y ≤ s) : g*y ≤ 2*(s-r) := by
  have := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt hg)
  have := Rat.mul_le_mul_of_nonneg_right (show g ≤ 1 by grind) (show 0 ≤ s-r by grind)
  grind
theorem compare_leap {r s y g c a b z : Rat}
    (hg : 0 < g) (hc : 0 < c) (he : g*y ≤ 2*(s-r))
    (hz : z ≤ 2*y) (ha : 0 ≤ a) (hb : b ≤ 8*c*z) :
    32*c*r-g*a ≤ 32*c*s-g*b := by
  have := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hc)
  have := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt (Rat.mul_pos hg hc))
  have := Rat.mul_nonneg (Rat.le_of_lt hg) ha
  have := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt hg)
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def allFees (t : Rat) := premium (H.prices d) (H.rounded d t)
theorem allFees_zero : H.allFees d 0 = 0 := by
  rw [allFees,H.coarse_zero',(grid_prices H d).premium_zero]
theorem rounded_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ H.rounded d x := by
  have := H.coarse_order' d _ _ Rat.le_refl hx
  rwa [H.coarse_zero'] at this

theorem leap {x y : Rat} (hx : 0 ≤ x) (he : x ≤ y)
    (hj : H.microPrice d x < H.microPrice d y) :
    gammaCF*y ≤ 2*(H.microPrice d y-H.microPrice d x) := by
  have hy := Rat.le_trans hx he
  refine micro_leap gamma_pos gamma_small ?_ hj (H.micro_up d hy).1
  by_cases ht : 0 < x
  · exact H.micro_spacing d ht (lt_le ht he) hj
  · have hw := Rat.le_antisymm (Rat.not_lt.mp ht) hx
    rw [hw,H.micro_zero',Rat.mul_zero]
    exact H.micro_nonneg d hy

theorem compare_fees :
    MonoOn (fun t => 32*crowded*H.microPrice d t - gammaCF*H.allFees d t) := by
  intro x y hx he
  have hy := Rat.le_trans hx he
  have hm := H.micro_order d x y hx he
  by_cases hj : H.microPrice d x < H.microPrice d y
  · exact compare_leap gamma_pos crowded_pos (H.leap d hx he hj) (H.rounded_twice d hy)
      ((grid_prices H d).premium_bounds (H.rounded_nonneg d hx)).1
      ((grid_prices H d).premium_bounds (H.rounded_nonneg d hy)).2
  · have hw := Rat.le_antisymm hm (Rat.not_lt.mp hj)
    dsimp only [allFees,rounded]
    rw [hw]; exact Rat.le_refl

end Instance.TrailSystem
end ConstrainedForest

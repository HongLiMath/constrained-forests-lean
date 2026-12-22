import StableFunds
/-! Arity 24 leaves enough room for normalizing the spanning-tree vector and deleting the light pairs. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem stable_space {k a z b : Rat} (hk : 0 ≤ k) (hm : k ≤ 24) (ha : 0 ≤ a)
    (hb : 1000000000*a ≤ b) (hz : z ≤ k*a) :
    z ≤ 24*a ∧ z+(a+a)*(2*k) ≤ b ∧ k*(k*(1000*a)) ≤ 600000*a := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hm ha
  have h3 := Rat.mul_le_mul_of_nonneg_right hm (Rat.mul_nonneg hk ha)
  have h4 := Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_left h1 (by decide +kernel))
  grind

theorem second_space {k : Nat} {z : Rat} {j : Nat} (hk : k ≤ 24) (hj : j < 48)
    (hz : z ≤ (k:Rat)*heightAt j) :
    z ≤ 24*heightAt j ∧ z+(heightAt j+heightAt j)*(2*(k:Rat)) ≤ heightAt (j+1) ∧
    (k:Rat)*((k:Rat)*secondCut j) ≤ secondDust j :=
  stable_space (Rat.natCast_nonneg (a:=k)) (Rat.natCast_le_natCast.mpr hk)
    (height_nn j) (height_gap hj) hz

theorem secondThreshold {j : Nat} {r : Rat} (hr : χ+r ≤ κ) :
    22*heightAt j+r < secondCut j :=
  (show ∀ a x r k : Rat, 0 < a → 0 < x → x+r ≤ k → k ≤ a → 22*a+r < 1000*a
    by intros; grind) _ _ _ _ (height_pos _) chi_pos hr (height_kappa _)
end ConstrainedForest

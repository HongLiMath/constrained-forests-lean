import RiseOrder
/-! Increments of a normalized clipped potential, including the last fractional record. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

def meter (j : Nat) (x y : Rat) := (1/betaAt j)*(least y (betaAt j)-least x (betaAt j))

theorem meter_scale (j : Nat) (x y : Rat) :
    betaAt j*meter j x y=least y (betaAt j)-least x (betaAt j) := by
  rw [meter,←Rat.mul_assoc,Rat.mul_comm (betaAt j),inv_right (beta_pos j),Rat.one_mul]

theorem meter_nn (j : Nat) (h : x ≤ y) : 0 ≤ meter j x y := by
  apply Rat.mul_nonneg (Rat.le_of_lt (inv_pos (beta_pos j)))
  unfold least;split <;> split <;> grind

theorem meter_max (j : Nat) (h : 0 ≤ x) (y : Rat) : meter j x y ≤ 1 := by
  apply Rat.le_of_mul_le_mul_left _ (beta_pos j)
  rw [meter_scale,Rat.mul_one]
  exact (show ∀ u v c : Rat, u ≤ c → 0 ≤ v → u-v ≤ c by intros;grind)
    _ _ _ (least_right _ _) (least_bound h (Rat.le_of_lt (beta_pos j)))

theorem meter_increment (j : Nat) (h : x ≤ y) : betaAt j*meter j x y ≤ y-x := by
  rw [meter_scale]
  unfold least;split <;> split <;> grind

theorem meter_after (h : x ≤ y) (hx : betaAt j ≤ x) : meter j x y=0 := by
  have he : ∀ x c : Rat, c ≤ x → least x c=c := by
    intro u v hv
    exact Rat.le_antisymm (least_right _ _) (least_bound hv Rat.le_refl)
  rw [meter,he _ _ (Rat.le_trans hx h),he _ _ hx,show betaAt j-betaAt j=0 from (show ∀ a : Rat, a-a=0 by intros;grind) _,Rat.mul_zero]

theorem attempt_bound (h : x ≤ y) (hx : x < b) (hv : v < a) (hy : x+v ≤ y) :
    v ≤ least y (b+a)-least x (b+a) := by
  unfold least;split <;> split <;> grind

theorem eta_large (j : Nat) : betaAt j ≤ etaAt j :=
  (show ∀ v : Rat, 0 < v → v ≤ 4096*v by intros;grind) _ (beta_pos j)
end ConstrainedForest.Instance.TrailSystem

import TradeVeto
/-! Remove the attempt frequency without enlarging the loss coefficient. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

namespace Trades
theorem normalize {g z r y a f x : Rat} (hr : 1000000*r=a)
    (hs : x*((999/1000)*r) ≤ g+r*y)
    (he : a*(y-z) ≤ 128*f) :
    a*(999*x-1000*z) ≤ 1000000000*g+128000*f := by
  have hh := fraction_scale 999 1000 (by decide +kernel) r
  subst a
  have hh' := congrArg (fun t : Rat => x*t) hh
  grind

theorem trim_cost (hj : j ∈ levels) (hw : 0 ≤ t)
    (hh : x ≤ uPower 35*t) (hb : v ≤ uPower 90*t)
    (hc : betaAt j*(999*y-1000*z) ≤ 1000000000*x+128000*v) :
    999*y ≤ 1000*z + 2*(uPower 20*t) := by
  have ht : 1000000000*x ≤ betaAt j*(uPower 20*t) := by
    have he := Rat.mul_le_mul_of_nonneg_left hh (show (0:Rat) ≤ 1000000000 by decide +kernel)
    rw [←Rat.mul_assoc] at he
    apply Rat.le_trans he
    rw [←Rat.mul_assoc]
    apply Rat.mul_le_mul_of_nonneg_right _ hw
    apply Rat.le_trans (up_gap (by decide : 1+20<35))
    rw [up_add,up_one]
    exact Rat.mul_le_mul_of_nonneg_right (level_unit hj) (up_nn _)
  have hf : 128000*v ≤ betaAt j*(uPower 20*t) := by
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hb (by decide +kernel))
    rw [←Rat.mul_assoc,←Rat.mul_assoc]
    apply Rat.mul_le_mul_of_nonneg_right _ hw
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (by decide +kernel : (128000:Rat) ≤ 1000000000) (up_nn _))
    apply Rat.le_trans (up_gap (by decide : 1+20<90))
    rw [up_add,up_one]
    exact Rat.mul_le_mul_of_nonneg_right (level_unit hj) (up_nn _)
  have he := Rat.le_trans hc (price_add ht hf)
  rw [←Rat.mul_add] at he
  exact (show ∀ a b c : Rat, 999*a-1000*b ≤ c+c → 999*a ≤ 1000*b+2*c by intros;grind)
    _ _ _ (Rat.le_of_mul_le_mul_left he (beta_pos _))
end Trades
end ConstrainedForest.Instance.TrailSystem

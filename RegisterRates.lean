import EntryCount
/-! Numerical budget for a single corridor, a test on the number of crossings, and one redirect. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

def laneCap : Rat := 1/50000
def stepCap : Rat := 3/4096
def postCap : Rat := 1/20000

theorem lane_to_step : laneCap ≤ stepCap := by decide +kernel
theorem lane_to_post : 2*laneCap ≤ postCap := by decide +kernel
theorem postCap_nn : 0 ≤ postCap := by decide +kernel
theorem stepCap_nn : 0 ≤ stepCap := by decide +kernel
theorem register_room (j : Nat) : 2*(betaAt j+etaAt j)+postCap+stepCap ≤ 1/1250 :=
  Rat.le_trans (Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr
    (Rat.mul_le_mul_of_nonneg_left (step_room j) (by decide +kernel)))) (by decide +kernel)

theorem slack_twice : 1+sourceSlack ≤ 2 :=
  (show ∀ x : Rat, x<1 → 1+x≤2 by intros;grind) _ slack_bounds.2.2.2.2.2.2

theorem laneCap_bound (hn : 0 ≤ x) (hs : x ≤ traceLimit) :
    (1+sourceSlack)*(2*x+3*uPower 90) ≤ laneCap := by
  have hu := up_pos 90
  have ht := (show ∀ x y : Rat, 0≤x → 0<y → 0≤2*x+3*y by intros;grind) _ _ hn hu
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right slack_twice ht) ?_
  exact (show ∀ x y z w : Rat, x ≤ z → 250000*z ≤ 1 → 1000000000*y ≤ 1 →
    50000*w=1 → 2*(2*x+3*y) ≤ w by intros;grind)
    _ _ _ _ hs (by decide +kernel) (up_tiny (by decide)) (by decide +kernel)

theorem pressure_bound : (1+sourceSlack)*(2+uPower 90) ≤ 3 := by
  have hf := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (up_small (j:=90) (by decide)))
    (Rat.le_of_lt slack_bounds.2.1)
  exact (show ∀ a b : Rat, a*b≤a*1 → a≤b → 1000000000*b≤1 → (1+a)*(2+b)≤3 by
    intros;grind) _ _ hf slack_bounds.2.2.2.1 (up_tiny (by decide))

theorem pressure_step (hx : x ≤ (1+sourceSlack)*(2+uPower 90)) : (1/4096)*x ≤ stepCap :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hx pressure_bound)
    (show (0:Rat)≤1/4096 by decide +kernel)) (by decide +kernel)
end ConstrainedForest.Instance.TrailSystem

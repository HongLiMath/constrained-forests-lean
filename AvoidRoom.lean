import DeviationFee
/-! The total exterior arrival rate is at most 1.1 and each single-source rate leaves room for five beta. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

theorem five_small (j : Nat) : 5*betaAt j ≤ 1 :=
  (show ∀ v : Rat, 40000*(4096*v)≤1 → 5*v≤1 by intros;grind) _ (eta_cap j)

theorem five_nonneg (j : Nat) : 0 ≤ 5*betaAt j :=
  Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (beta_pos j))

theorem slack_plus (hx : x ≤ 2) : (1+sourceSlack)*x ≤ x+2*uPower 90 := by
  have hs := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt slack_bounds.2.1)
  exact (show ∀ x s u : Rat, s*x ≤ s*2 → s ≤ u → (1+s)*x ≤ x+2*u by
    intros;grind) _ _ _ hs slack_bounds.2.2.2.1

theorem avoid_total (j : Nat) (hx : x ≤ 1+betaAt j+2*uPower 90) :
    10*((1+sourceSlack)*x) ≤ 11 := by
  have hh := (show ∀ x b u : Rat, x ≤ 1+b+2*u → 40000*(4096*b) ≤ 1 →
      1000000000*u ≤ 1 → x ≤ 2 ∧ 10*(x+2*u) ≤ 11 by intros;grind)
    _ _ _ hx (eta_cap j) (up_tiny (by decide))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (slack_plus hh.1) (by decide +kernel)) hh.2

theorem avoid_single (hj : j ∈ levels) (hx : x+etaAt j ≤ 1+betaAt j+2*uPower 90) :
    (1+sourceSlack)*x ≤ 1-5*betaAt j := by
  have hh := (show ∀ x b u : Rat, x+4096*b ≤ 1+b+2*u → 0 < b →
    1000000000*u ≤ b → x ≤ 2 ∧ x+2*u ≤ 1-5*b by intros;grind)
    _ _ _ hx (beta_pos j) (sub_unit hj)
  exact Rat.le_trans (slack_plus hh.1) hh.2

theorem unitCF_pos : 0 < unitCF := hp_pos _
theorem unit_inv : 0 < 1/unitCF := inv_pos unitCF_pos
theorem bypass_min (hj : j ∈ levels) (hx : 5*betaAt j ≤ 5*x) : unitCF ≤ x :=
  (show ∀ u v x : Rat, u≤v → 5*v≤5*x → u≤x by intros;grind) _ _ _ (level_unit hj) hx
end ConstrainedForest.Instance.TrailSystem

import ChooseTree
/-! The multiplier on the ticket cost covers all adverse credits with at least half to spare. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

theorem treePriority_pos : 0 < treePriority :=
  Rat.mul_pos (by decide +kernel) (inv_pos (up_pos 40))
theorem priority_cancel : treePriority*uPower 40=64 := by
  rw [treePriority,Rat.mul_assoc,inv_right (up_pos 40),Rat.mul_one]

theorem priority_error : treePriority*uPower 85=64*uPower 45 := by
  rw [show 85=40+45 by rfl,up_add,←Rat.mul_assoc,priority_cancel]

theorem priority_ample : 128*(1/unitCF) ≤ treePriority := by
  apply Rat.le_of_mul_le_mul_right _ (up_pos 40)
  rw [priority_cancel,show 40=1+39 by rfl,up_add,up_one,Rat.mul_assoc,←Rat.mul_assoc
    (1/unitCF),inv_right unitCF_pos,Rat.one_mul]
  exact (show ∀ x : Rat, 1000000000*x≤1 → 128*x ≤ 64 by intros;grind)
    _ (up_tiny (by decide))

theorem mu_minute : 1000000000*μ ≤ 1 := by
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (hp_anti (show 30 ≤ 64 by decide))
    (by decide +kernel)) (by decide +kernel)

theorem original_close (hx : 0 ≤ x) (hy : gap y x ≤ 62*μ*x) :
    x ≤ 2*y ∧ y ≤ 2*x := by
  have hh := Rat.mul_le_mul_of_nonneg_right mu_minute hx
  rw [Rat.one_mul] at hh
  rw [gap_le] at hy
  exact (show ∀ m x y : Rat, 0≤x → 1000000000*m*x≤x → y-x≤62*m*x ∧ x-y≤62*m*x →
    x ≤ 2*y ∧ y ≤ 2*x by intros;grind) _ _ _ hx hh hy

theorem inv_priority (hv : v ≤ x) (hx : 0 ≤ x) :
    2*(64*((1/unitCF)*v)) ≤ treePriority*x := by
  have hn := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt unit_inv)
  have hp := Rat.mul_le_mul_of_nonneg_right priority_ample hx
  rw [Rat.mul_assoc] at hp
  exact (show ∀ v x a : Rat, v≤x → 128*x≤a → 2*(64*v)≤a by intros;grind)
    _ _ _ hn hp

theorem tree_target (hx : treePriority*x ≤ 64*y) : x ≤ uPower 40*y := by
  apply Rat.le_of_mul_le_mul_left _ treePriority_pos
  rw [←Rat.mul_assoc,priority_cancel]
  exact hx
end ConstrainedForest.Instance.TrailSystem

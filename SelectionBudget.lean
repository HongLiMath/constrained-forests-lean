import TreePriority
/-! In the final bound, credits have already been restored. Thus the remaining loss is nonnegative. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

theorem potential_shift {m f : Rat}
    (hs : treePriority*x+(u-v) ≤ treePriority*y) (hm : c+y-f ≤ uPower 85*m)
    (hv : v ≤ 64*((1/1250)*z)) :
    treePriority*(c+x-f)+u ≤ 64*(uPower 45*m)+64*((1/1250)*z) := by
  have hh := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt treePriority_pos)
  rw [←Rat.mul_assoc,priority_error] at hh
  refine Rat.le_trans ?_ (Rat.add_le_add_left.mpr hv)
  exact (show ∀ d x y c f u v a b : Rat, d*x+(u-v) ≤ d*y → d*(c+y-f)≤64*a*b →
      d*(c+x-f)+u≤64*(a*b)+v by intros;grind)
    _ _ _ _ _ _ _ _ _ hs hh

theorem priority_budget {m : Rat} (hm : 0 ≤ m) (hg : gap z m ≤ 62*μ*m)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : treePriority*x+u ≤ 64*(uPower 45*m)+64*((1/1250)*z))
    (hb : y ≤ u+64*((1/unitCF)*v)) (hv : v ≤ x) :
    x ≤ uPower 35*m ∧ y ≤ 64*((1/1000)*z) := by
  obtain ⟨h1,h2⟩ := original_close hm hg
  have h3 := Rat.mul_le_mul_of_nonneg_right (up_tiny (j:=45) (by decide)) hm
  rw [Rat.one_mul,Rat.mul_assoc] at h3
  have hr := inv_priority hv hx
  have hc := Rat.mul_nonneg (Rat.le_of_lt treePriority_pos) hx
  have hk (z : Rat) : 1250*((1/1250)*z)=z := by
    rw [←Rat.mul_assoc,show (1250:Rat)*(1/1250)=1 by decide +kernel,Rat.one_mul]
  have hl (z : Rat) : 1000*((1/1000)*z)=z := by
    rw [←Rat.mul_assoc,show (1000:Rat)*(1/1000)=1 by decide +kernel,Rat.one_mul]
  have hd := (show ∀ x y z m a b c u v : Rat, 0 ≤ m → m ≤ 2*z → z ≤ 2*m →
      0≤x → 0≤y → 1000000000*a≤m → 1250*b=z → 1000*c=z → x+u ≤ 64*a+64*b →
      y ≤ u+v → 2*v ≤ x → x ≤ 64*m ∧ y ≤ 64*c by intros;grind)
    _ _ _ _ _ _ _ _ _ hm h1 h2 hc hy h3 (hk z) (hl z) ht hb hr
  exact ⟨Rat.le_trans (tree_target hd.1) (Rat.mul_le_mul_of_nonneg_right
    (up_anti (by decide)) hm),hd.2⟩
end ConstrainedForest.Instance.TrailSystem

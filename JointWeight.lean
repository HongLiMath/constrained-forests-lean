import TraceScales
/-! A geometric bound simultaneously controls the total selected mass and every prefix. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

variable {f : Nat → Rat}

theorem preceding_bound (hv : 0 ≤ v) (hc : ∀ j ∈ levels, betaAt j*f j ≤ v)
    (hk : k ≤ 64) :
    98304*betaAt k*rs (List.range k) f ≤ v := by
  induction k with
  | zero => simpa [rs_nil,Rat.mul_zero] using hv
  | succ k ih =>
    rw [List.range_succ,rs_append,rs_cons,rs_nil,Rat.add_zero]
    have hh := ih (by omega)
    have he := hc k (level_mem.mpr (by omega))
    rw [←next_target k] at he hh
    exact (show ∀ b x y v : Rat, 0 ≤ v → 98304*(131072*b)*x ≤ v →
      131072*b*y ≤ v → 98304*b*(x+y) ≤ v by intros;grind)
      _ _ _ _ hv hh he

theorem simultaneous_weight (hv : 0 ≤ v) (hc : ∀ j ∈ levels, betaAt j*f j ≤ v)
    (hu : ∀ j ∈ levels, f j ≤ 1)
    (he : ∀ j ∈ levels, 0 < f j → v < etaAt j)
    (hk : k ≤ 64) :
    rs (List.range k) f ≤ 25/24 := by
  induction k with
  | zero => rw [List.range_zero,rs_nil];decide +kernel
  | succ k ih =>
    rw [List.range_succ,rs_append,rs_cons,rs_nil,Rat.add_zero]
    have hj : k ∈ levels := level_mem.mpr (by omega)
    have hk' : k ≤ 64 := by omega
    by_cases hp : 0 < f k
    · have ht := preceding_bound hv hc hk'
      have hb : 24*rs (List.range k) f ≤ 1 := by
        apply Rat.le_of_mul_le_mul_left _ (beta_pos k)
        exact (show ∀ b x v : Rat, 98304*b*x ≤ v → v < 4096*b → b*(24*x) ≤ b*1
          by intros;grind) _ _ _ ht (he k hj hp)
      exact (show ∀ x y : Rat, 24*x ≤ 1 → y ≤ 1 → x+y ≤ 25/24 by intros;grind)
        _ _ hb (hu k hj)
    · exact (show ∀ x y : Rat, x ≤ 25/24 → ¬0 < y → x+y ≤ 25/24 by intros;grind)
        _ _ (ih hk') hp

theorem joint_weight (hv : 0 ≤ v) (hc : ∀ j ∈ levels, betaAt j*f j ≤ v)
    (hu : ∀ j ∈ levels, f j ≤ 1)
    (he : ∀ j ∈ levels, 0 < f j → v < etaAt j) :
    rs levels f ≤ 25/24 ∧ minBeta*rs levels f ≤ 2*v := by
  refine ⟨simultaneous_weight hv hc hu he (Nat.le_refl _),?_⟩
  have ha := preceding_bound hv hc (Nat.le_refl 64)
  unfold minBeta
  rw [←next_target 63]
  exact (show ∀ b x v : Rat, 0 ≤ v → 98304*b*x ≤ v → 131072*b*x ≤ 2*v by
    intros;grind) _ _ _ hv ha
#print axioms joint_weight
end ConstrainedForest.Instance.TrailSystem

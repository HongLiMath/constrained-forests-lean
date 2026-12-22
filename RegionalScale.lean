import VectorTotals
/-! The smaller regional threshold still exceeds the common unit. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

theorem regional_scale (hj : j ∈ levels) : unitCF ≤ regLimit j true := by
  apply Rat.le_of_mul_le_mul_left _ (by decide +kernel : (0:Rat) < 16777216)
  rw [Sampled.limit_scale]
  apply Rat.le_trans _ (beta_lower hj)
  have hc : 16777216 * halfPow 24 = 1 := by decide +kernel
  have he : unitCF ≤ halfPow 24*minBeta := by
    unfold minBeta betaAt
    rw [←hp_add]
    exact hp_anti (by decide : 24+(32+17*63) ≤ 2200)
  have hh := Rat.mul_le_mul_of_nonneg_left he (by decide +kernel : (0:Rat) ≤ 16777216)
  rwa [←Rat.mul_assoc,hc,Rat.one_mul] at hh

theorem regional_low (hj : j ∈ levels) (hz : 0 ≤ z)
    (hh : regLimit j true*x ≤ 24*y) (hy : y ≤ uPower 85*z) :
    x ≤ 24*(μ*z) := by
  have he := Rat.mul_le_mul_of_nonneg_left (divide_unit (i:=84) (regional_scale hj) hy hz)
    (by decide +kernel : (0:Rat) ≤ 24)
  have hg : uPower 84 ≤ μ := hp_anti (show 64 ≤ 2200*84 by decide +kernel)
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right hg hz) (by decide +kernel : (0:Rat) ≤ 24))
  apply Rat.le_trans _ he
  have hp := Sampled.limit_pos j true
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [←Rat.mul_assoc,Rat.mul_comm _ (24:Rat),Rat.mul_assoc,←Rat.mul_assoc (regLimit j true),
    Rat.mul_comm _ (1/regLimit j true),inv_right hp,Rat.one_mul]
  exact hh

theorem regional_high (j : Nat) (hh : regLimit j false*x ≤ 24*y)
    (hy : y ≤ 70000000*μ*z) : x ≤ 215040000000*(μ*z) := by
  have hr : 128*regLimit j false=1 := by exact (by decide +kernel : (128:Rat)*(1/128)=1)
  have hd := congrArg (· * x) hr
  dsimp only at hd
  rw [Rat.mul_assoc,Rat.one_mul] at hd
  rw [Rat.mul_assoc] at hy
  grind
end ConstrainedForest.Instance.TrailSystem

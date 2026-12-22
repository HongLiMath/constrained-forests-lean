import BinaryPrice
/-! A division by the smallest threshold costs less than one power of the common unit. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

theorem level_unit (hj : j ∈ levels) : unitCF ≤ betaAt j :=
  Rat.le_trans beta_unit (beta_lower hj)
theorem eta_unit (hj : j ∈ levels) : unitCF ≤ etaAt j :=
  Rat.le_trans (level_unit hj) (eta_large _)

theorem divide_unit (hx : unitCF ≤ x) (hy : y ≤ uPower (1+i)*z)
    (hz : 0 ≤ z) : (1/x)*y ≤ uPower i*z := by
  have hp := up_pos 1
  rw [up_one] at hp
  have ht := lt_le hp hx
  apply Rat.le_of_mul_le_mul_left _ ht
  rw [←Rat.mul_assoc,Rat.mul_comm x (1/x),inv_right ht,Rat.one_mul]
  rw [up_add,up_one,Rat.mul_assoc] at hy
  exact Rat.le_trans hy (Rat.mul_le_mul_of_nonneg_right hx (Rat.mul_nonneg (up_nn _) hz))

theorem separated_scales (h : i < j) (hz : 0 ≤ z) : 1000000000*(uPower j*z) ≤ uPower i*z := by
  rw [←Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (up_gap h) hz

theorem binary_numbers (hw : 0 ≤ a) (hx : 0 ≤ x) (he : 1000000000*b ≤ x)
    (hj : 1000000000*c ≤ x)
    (h : 63*sigma0*r ≤ 384*(b+(2*buyCap*a+2*buyScale*v)))
    (hv : (1/minBeta)*v ≤ c) :
    r ≤ 13*a+64*x := by
  unfold buyScale at h
  have hs : 2048*sigma0=1 := by decide +kernel
  have hc : 49152*buyCap=25 := by decide +kernel
  have h1 := congrArg (· * r) hs
  have h2 := congrArg (· * a) hc
  have h3 := congrArg (· * ((1/minBeta)*v)) hs
  dsimp only at h1 h2 h3
  grind
end ConstrainedForest.Instance.TrailSystem

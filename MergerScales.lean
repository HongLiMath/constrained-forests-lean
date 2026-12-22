import DirectionBudget
/-! Dyadic tolerances for the merger estimates. Numerical comparisons
use exponents only, even for the largest constants. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal

def unitCF := halfPow 2200
def ξ := halfPow 220000
def bTwo := halfPow (220000+1440)
def κ := halfPow (100*(220000+1440))
def bOne := halfPow R₀
def tolerance := halfPow (300*R₀)
def arityLimit := 2^R₀
def chainExponent : Nat := 220000
def chainSize : Nat := 2^chainExponent

theorem xi_eq : ξ = unitCF^100 := (hp_mul 2200 100)
theorem bTwo_eq : bTwo = ξ*halfPow 1440 := hp_add _ _
theorem kappa_eq : κ = bTwo^100 := by
  rw [κ,bTwo,Nat.mul_comm,hp_mul]
theorem bOne_eq : bOne = κ^200 := by
  unfold κ bOne; rw [← hp_mul,show R₀ = 100*(220000+1440)*200 by decide +kernel]
theorem tolerance_eq : tolerance = bOne^300 := by
  rw [tolerance,bOne,Nat.mul_comm,hp_mul]
theorem arityLimit_eq : (arityLimit:Rat)*bOne = 1 := hp_recip _
theorem chainSize_eq : (chainSize:Rat)*ξ = 1 := hp_recip chainExponent
theorem tolerance_pos : 0 < tolerance := hp_pos _
theorem initial_absorb : 200000000*outerFactor ≤ tolerance := by
  have hh : 200000000 * halfPow 28 ≤ 1 := by decide +kernel
  have ht := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt tolerance_pos)
  rw [Rat.one_mul,Rat.mul_assoc,tolerance,← hp_add] at ht
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 28+300*R₀ ≤ B₀ by decide +kernel)) (by decide +kernel)) ht

theorem lambdaC_outer : lambdaC ≤ outerFactor :=
  hp_anti (by decide +kernel : B₀ ≤ L₂/2)
theorem chi_outer : χ ≤ outerFactor :=
  hp_anti (by decide +kernel : B₀ ≤ 10*L₂)
theorem lambda_outer : lambdaCF ≤ outerFactor :=
  hp_anti (by decide +kernel : B₀ ≤ lamExp)
theorem waste_outer : wasteFactor ≤ outerFactor :=
  hp_anti (by decide +kernel : B₀ ≤ 70*L₂)
theorem gamma_to_lC : gammaCF^90 ≤ lambdaC :=
  Rat.le_trans (gamma_power_le (by decide +kernel)) (hp_anti (by decide +kernel : L₂/2 ≤ gamExp))
theorem gamma89_outer : gammaCF^89 ≤ outerFactor :=
  Rat.le_trans (gamma_power_le (by decide +kernel)) (hp_anti (by decide +kernel : B₀ ≤ gamExp))
theorem crowded_outer : crowded*gammaCF^90 ≤ outerFactor := by
  unfold crowded gammaCF outerFactor
  rw [← hp_mul,← twoZ_half,← twoZ_half,← twoZ_add]
  exact twoZ_mono (by decide +kernel)

theorem rounded_base_arith {W p L B a g : Rat} (hw : 0 < W) (hp : 0 < p)
    (hs : 11000*p ≤ 1) (hg : g ≤ p) (he : gap W L ≤ g*W)
    (hb : L ≤ B) (hc : B ≤ (1+2*p)*L) (ha : a ≤ 2*B) :
    gap B W ≤ 8*p*W ∧ 2*B ≤ 3*W ∧ a ≤ 3*W := by
  have hw' := Rat.le_of_lt hw
  have hl := Rat.mul_le_mul_of_nonneg_right hg hw'
  have h1 := Rat.mul_le_mul_of_nonneg_right hs hw'
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hp) hw'
  rw [gap_le] at he ⊢
  have hx : L ≤ 2*W := by grind
  have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt hp)
  grind

theorem initial_charge_arith {W D C p F L T g : Rat}
    (hd : 0 ≤ D) (hc : 0 ≤ C) (hp : 0 ≤ p) (hf : 0 ≤ F)
    (hl : 0 ≤ L) (ht : 0 ≤ T) (he : D+C+p+F+L+T ≤ g*W) :
    p ≤ g*W ∧ L ≤ g*W ∧ C+p+F+L+T ≤ g*W := by grind

end ConstrainedForest

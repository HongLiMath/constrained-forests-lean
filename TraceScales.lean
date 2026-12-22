import TwoColors
/-! The 64 levels are indexed from zero. The smallest target is the dyadic number with exponent 1103. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

def levels := List.range 64
def betaAt (j : Nat) := halfPow (32+17*j)
def etaAt (j : Nat) := 4096*betaAt j
def tauAt (j : Nat) := 4*betaAt j
def hitBase (j : Nat) := (1/10:Rat)*(etaAt j * etaAt j)
def minBeta := betaAt 63
def sigma0 : Rat := 1/2048

theorem level_mem : j ∈ levels ↔ j < 64 := List.mem_range
theorem beta_pos (j : Nat) : 0 < betaAt j := hp_pos _
theorem eta_pos (j : Nat) : 0 < etaAt j := Rat.mul_pos (by decide +kernel) (beta_pos j)
theorem tau_pos (j : Nat) : 0 < tauAt j := Rat.mul_pos (by decide +kernel) (beta_pos j)
theorem beta_anti (h : i ≤ j) : betaAt j ≤ betaAt i := hp_anti (by omega)
theorem minBeta_pos : 0 < minBeta := beta_pos _
theorem beta_lower (hj : j ∈ levels) : minBeta ≤ betaAt j :=
  beta_anti (Nat.le_of_lt_succ (level_mem.mp hj))
theorem beta_zero : 16384*betaAt 0=traceLimit := by
  change 16384*halfPow (14+18)=halfPow 18
  rw [hp_add,←Rat.mul_assoc,show (16384:Rat)*halfPow 14=1 by decide +kernel,Rat.one_mul]

theorem next_target (j : Nat) : 131072*betaAt (j+1)=betaAt j := by
  unfold betaAt
  rw [show 32+17*(j+1)=17+(32+17*j) by omega,hp_add,←Rat.mul_assoc,
    show (131072:Rat)*halfPow 17=1 by decide +kernel,Rat.one_mul]

theorem target_tiny (j : Nat) : 16384*betaAt j ≤ traceLimit := by
  rw [←beta_zero]
  exact Rat.mul_le_mul_of_nonneg_left (beta_anti (Nat.zero_le _)) (by decide +kernel)

theorem step_room (j : Nat) : betaAt j + etaAt j ≤ traceLimit :=
  (show ∀ a b : Rat, 0 < a → 16384*a ≤ b → a+4096*a ≤ b by intros;grind)
    _ _ (beta_pos j) (target_tiny j)

theorem eta_cap (j : Nat) : 40000*etaAt j ≤ 1 :=
  (show ∀ a b : Rat, 16384*a ≤ b → 10000*b ≤ 1 → 40000*(4096*a) ≤ 1 by
    intros;grind) _ _ (target_tiny j) Sampled.trace_tiny

theorem beta_unit : unitCF ≤ minBeta := hp_anti (by decide : 32+17*63 ≤ 2200)
end ConstrainedForest.Instance.TrailSystem

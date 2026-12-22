import TreePosition
/-! All 48 comparisons are made on exact powers of two. No evaluation of a huge denominator is needed. -/
set_option autoImplicit false
namespace ConstrainedForest
def secondPower (i : Nat) := halfPow (i*(220000+1440))
def heightAt (j : Nat) := halfPow (220000+30*(48-j))
theorem sp_pos (i : Nat) : 0 < secondPower i := hp_pos _
theorem sp_nn (i : Nat) : 0 ≤ secondPower i := Rat.le_of_lt (sp_pos _)
theorem sp_one : secondPower 1=bTwo := by rw [secondPower,Nat.one_mul];rfl
theorem sp_add (i j : Nat) : secondPower (i+j) = secondPower i*secondPower j := by
  rw [secondPower,secondPower,secondPower,Nat.add_mul,hp_add]
theorem sp_anti {i j : Nat} (h : i ≤ j) : secondPower j ≤ secondPower i :=
  hp_anti (Nat.mul_le_mul_right _ h)
theorem sp_gap {i j : Nat} (h : i < j) : 1000000000*secondPower j ≤ secondPower i := by
  have hx : 1000000000*halfPow 30 ≤ 1 := by decide +kernel
  have hh := Rat.mul_le_mul_of_nonneg_right hx (sp_nn i)
  rw [Rat.one_mul,Rat.mul_assoc,secondPower,←hp_add] at hh
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 30+i*(220000+1440) ≤ j*(220000+1440) by omega))
      (by decide +kernel)) hh

theorem height_pos (j : Nat) : 0 < heightAt j := hp_pos _
theorem height_first : heightAt 0=secondPower 1 := by
  rw [sp_one];rfl
theorem height_le (j : Nat) : heightAt j ≤ ξ := hp_anti (Nat.le_add_right _ _)
theorem height_ge (j : Nat) : secondPower 1 ≤ heightAt j :=
  hp_anti (show 220000+30*(48-j) ≤ 1*(220000+1440) by omega)
theorem height_mono (j : Nat) : heightAt j ≤ heightAt (j+1) :=
  hp_anti (show 220000+30*(48-(j+1)) ≤ 220000+30*(48-j) by omega)
theorem height_gap {j : Nat} (hj : j < 48) : 1000000000*heightAt j ≤ heightAt (j+1) := by
  unfold heightAt
  rw [show 220000+30*(48-j)=30+(220000+30*(48-(j+1))) by omega,hp_add,←Rat.mul_assoc]
  have hh := Rat.mul_le_mul_of_nonneg_right
    (show 1000000000*halfPow 30 ≤ 1 by decide +kernel) (Rat.le_of_lt (height_pos (j+1)))
  rw [Rat.one_mul] at hh
  exact hh
theorem height_small (j : Nat) : 1000000000*heightAt j ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (height_le j)
    (hp_anti (show 30 ≤ 220000 by decide))) (by decide +kernel)) (by decide +kernel)
theorem height_kappa (j : Nat) : κ ≤ heightAt j :=
  Rat.le_trans (sp_anti (show 1 ≤ 100 by decide)) (height_ge _)
end ConstrainedForest

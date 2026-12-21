import ExteriorPrices
/-! A telescoping upper bound on the weighted price of the two
outer portions, including arbitrary changes in the direction of depth. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding
variable {x y t k c e u v l : Rat} {xs : List Rat} {q : Phase}
theorem least_eq_right (h : t ≤ x) : least x t = t := by
  unfold least; split
  next he => exact Rat.le_antisymm he h
  rfl
theorem least_twice (h : t ≤ k) (x : Rat) : least (least x k) t = least x t := by
  unfold least
  split
  · rfl
  next he =>
    have hx := Rat.le_of_lt (Rat.not_le.mp he)
    change least k t = least x t
    rw [least_eq_right h,least_eq_right (Rat.le_trans h hx)]

def cappedPrice (xs : List Rat) (t x : Rat) := primitive xs (least x t)
def armPotential (xs : List Rat) (t k x : Rat) :=
  densityCap*least x k - cappedPrice xs t x

theorem arm_arithmetic {U x y u v a b : Rat}
    (h : b-a ≤ U*(v-u)) (hm : U*(v-u) ≤ U*(y-x)) :
    U*u-a ≤ U*v-b ∧ (b-a)+(U*v-b-(U*u-a)) ≤ U*(y-x) := by
  grind

namespace Rounding.GridPrices
variable (h : GridPrices q xs)
include h
theorem cap_step (ht : t ≤ k) (he : x ≤ y) :
    cappedPrice xs t x ≤ cappedPrice xs t y ∧
    armPotential xs t k x ≤ armPotential xs t k y ∧
    (cappedPrice xs t y - cappedPrice xs t x) +
      (armPotential xs t k y - armPotential xs t k x) ≤ densityCap*(y-x) := by
  obtain ⟨hl,hr⟩ := least_step he k
  obtain ⟨ha,hb⟩ := least_step hl t
  rw [least_twice ht,least_twice ht] at ha hb
  have hu := Rat.le_of_lt cap_pos
  exact ⟨h.monotone ha,arm_arithmetic
    (Rat.le_trans (h.step ha).2 (Rat.mul_le_mul_of_nonneg_left hb hu))
    (Rat.mul_le_mul_of_nonneg_left hr hu)⟩

theorem arm_gap (ht : t ≤ k) (x y : Rat) :
    gap (cappedPrice xs t x) (cappedPrice xs t y) +
    gap (armPotential xs t k x) (armPotential xs t k y) ≤ densityCap*gap x y := by
  by_cases he : x ≤ y
  · obtain ⟨ha,hb,hc⟩ := h.cap_step ht he
    rw [gap,if_pos ha,gap,if_pos hb,gap,if_pos he]
    exact hc
  · have hf := Rat.le_of_lt (Rat.not_le.mp he)
    obtain ⟨ha,hb,hc⟩ := h.cap_step ht hf
    rw [gap_comm,gap_comm (armPotential xs t k x),gap_comm x y,
      gap,if_pos ha,gap,if_pos hb,gap,if_pos hf]
    exact hc

theorem arm_zero (ht : 0 ≤ t) (hk : t ≤ k) : armPotential xs t k 0 = 0 := by
  rw [armPotential,cappedPrice,least,if_pos (Rat.le_trans ht hk),least,if_pos ht,
    h.zero,Rat.mul_zero]; decide +kernel
end Rounding.GridPrices

def armReflect (xs : List Rat) (t c e : Rat) :=
  reflect c (densityCap*(c/2-e)-primitive xs t) (armPotential xs t (c/2-e))

theorem Positioned.arm (h : Positioned c u v l) (ha : Heights c e u x) (hb : Heights c e v y)
    (hp : GridPrices q xs) (ht : t ≤ c/2-e) (he : gap x y = l) :
    let F := armReflect xs t c e
    gap (cappedPrice xs t x) (cappedPrice xs t y) + (F v y - F u x) ≤ densityCap*l := by
  have hk : ∀ z, c/2-e ≤ z →
      armPotential xs t (c/2-e) z = densityCap*(c/2-e)-primitive xs t := by
    intro z hz
    rw [armPotential,cappedPrice,least_eq_right hz,least_eq_right (Rat.le_trans ht hz)]
  dsimp only [armReflect]
  rw [h.change ha hb hk,← he]
  apply Rat.le_trans _ (hp.arm_gap ht x y)
  apply Rat.add_le_add_left.mpr
  have he' := gap_le.mp (Rat.le_refl
    (a:=gap (armPotential xs t (c/2-e) x) (armPotential xs t (c/2-e) y)))
  split
  · exact he'.2
  · exact he'.1
end ConstrainedForest

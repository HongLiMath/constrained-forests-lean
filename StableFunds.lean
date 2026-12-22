import StableTrial
/-! A common slack of aⱼ suffices for all prescribed shapes. The usable edge cutoff is 1000 aⱼ. -/
set_option autoImplicit false
namespace ConstrainedForest
open Instance.TrailSystem
def secondCut (j : Nat) := 1000*heightAt j
def secondDust (j : Nat) := 600000*heightAt j
def secondRate (j : Nat) := 2*heightAt j

theorem height_nn (j : Nat) : 0 ≤ heightAt j := Rat.le_of_lt (height_pos _)
theorem height_bounds (j : Nat) :
    heightAt j < 1 ∧ heightAt j ≤ 1/5 ∧ 100*heightAt j ≤ 1 ∧
    100*secondRate j ≤ 1 ∧ secondRate j ≤ 1/2 ∧ secondRate j ≤ 1 ∧
    heightAt j ≤ secondDust j ∧ 100*secondDust j ≤ 1 ∧ 0 < secondCut j :=
  (show ∀ a : Rat, 0 < a → 1000000000*a ≤ 1 →
    a < 1 ∧ a ≤ 1/5 ∧ 100*a ≤ 1 ∧ 100*(2*a) ≤ 1 ∧ 2*a ≤ 1/2 ∧ 2*a ≤ 1 ∧
    a ≤ 600000*a ∧ 100*(600000*a) ≤ 1 ∧ 0 < 1000*a by intros;grind)
      _ (height_pos _) (height_small _)

theorem second_scale (j : Nat) : PrescriptionScale 24 (24*heightAt j) (heightAt j)
    (heightAt j) (secondCut j) (secondPower 8) (secondRate j) := by
  have hh := Rat.le_trans (sp_gap (show 1 < 8 by decide)) (height_ge j)
  have hx : ∀ a p : Rat, 0 < a → 1000000000*a ≤ 1 → 0 < p → 1000000000*p ≤ a →
      PrescriptionScale 24 (24*a) a a (1000*a) p (2*a) := by
    intro a p ha hb hp hc
    refine ⟨by grind,by grind,Rat.le_refl,by grind,by grind,hp,?_,?_⟩
    · change 2*(2*24*24*p) ≤ a
      grind
    · change 2*(2*24*24*p)*24 ≤ 1000*a
      grind
  exact hx _ _ (height_pos _) (height_small _) (sp_pos _) hh

theorem second_dust_gap {j : Nat} (hj : j < 48) : 2*secondDust j < heightAt (j+1) :=
  (show ∀ a b : Rat, 0 < a → 1000000000*a ≤ b → 2*(600000*a) < b by intros;grind)
    _ _ (height_pos _) (height_gap hj)
end ConstrainedForest

import PTEventGrid
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Projection at a specified multiplier is affine on the active coordinates. The slope of the budget usage depends only on the prices and a subset of the edges. -/
set_option maxHeartbeats 900000
namespace BudgetProjection
variable {I : Instance} {d k : Nat}
def intercept (x c t : Rat) := if x-t*c ≤ 0 then 0 else if 1 ≤ x-t*c then 1 else x
def active (x c t : Rat) := if x-t*c ≤ 0 then 0 else if 1 ≤ x-t*c then 0 else c
def base (I : Instance) (z : I.Point) (t : Rat) (e : Fin I.m) :=
  intercept (z e) (I.price e) t
def rate (I : Instance) (z : I.Point) (t : Rat) (e : Fin I.m) :=
  active (z e) (I.price e) t
def slope (I : Instance) (z : I.Point) (t : Rat) := I.weight (rate I z t)

theorem active_cases (x c t : Rat) : active x c t = 0 ∨ active x c t = c := by
  unfold active
  split <;> try split
  all_goals simp

theorem affine (I : Instance) (z : I.Point) (t : Rat) (e : Fin I.m) :
    I.shifted z t e = base I z t e - t*rate I z t e := by
  unfold Instance.shifted base rate intercept active box
  split <;> try split
  all_goals grind

theorem affineUsage (I : Instance) (z : I.Point) (t : Rat) :
    I.usage z t = I.weight (base I z t) - t*slope I z t := by
  unfold Instance.usage slope
  simp only [Instance.weight_rs,← rs_smul,← rs_sub]
  apply rs_congr
  intro e _
  rw [affine]
  grind

theorem constant {z : I.Point} {t : Rat} (h : slope I z t=0) :
    I.shifted z t = base I z t := by
  funext e
  rw [affine]
  have he : ∀ j, 0 ≤ I.price j*rate I z t j := by
    intro j
    unfold rate
    rcases active_cases (z j) (I.price j) t with hx|hx
    · rw [hx,Rat.mul_zero]; exact Rat.le_refl
    rw [hx]; exact sq_nonneg _
  have hh := rs_ge (xs:=List.finRange I.m) (f:=fun i => I.price i*rate I z t i)
    (fun j _ => he j) (mem_all e)
  change I.price e*rate I z t e ≤ slope I z t at hh
  rw [h] at hh
  have hn : rate I z t e = 0 := by
    unfold rate at hh ⊢
    rcases active_cases (z e) (I.price e) t with hx|hx
    · exact hx
    rw [hx] at hh ⊢
    have heq := Rat.le_antisymm hh (sq_nonneg _)
    grind
  rw [hn,Rat.mul_zero]
  grind

theorem rateGrid {z : I.Point} {t : Rat} (hp : ∀ e, OnGrid d k (I.price e)) (e : Fin I.m) :
    OnGrid d k (rate I z t e) := by
  unfold rate
  rcases active_cases (z e) (I.price e) t with h|h
  · rw [h]; exact .zero ..
  rw [h]; exact hp e

theorem baseGrid {z : I.Point} {t : Rat} (hd : Scale d k) (hz : ∀ e, OnGrid d k (z e))
    (e : Fin I.m) : OnGrid d k (base I z t e) := by
  unfold base intercept
  split
  · exact .zero ..
  split
  · exact .one hd
  exact hz e
end BudgetProjection
end ConstrainedForest.PT

import OccupiedSteps
/-! The microprice error pays for both sides of each strict
coarse merger with the coefficient 24. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal

theorem increments_diff {n : Nat} (qs : Log n) (U : Group n → Rat)
    (f g : Rat → Rat) (a b z : Rat) :
    increments U (fun p => a*f p-b*g p) z qs = a*increments U f z qs - b*increments U g z qs := by
  induction qs generalizing z with
  | nil => simp only [increments]; grind
  | cons q qs ih =>
    simp only [increments,ih]
    grind

theorem stepped {xs : List Rat} {x y : Rat} (h : x ≤ y) :
    premium xs y-premium xs x =
    rs (xs.filter (fun p => decide (x < p ∧ p ≤ y))) (fun p => 2*p) := by
  rw [premium,premium,← rs_sub,rs_filter]
  apply rs_congr
  intro p _
  by_cases hl : p ≤ x
  · simp [tranche,hl,Rat.le_trans hl h,Rat.not_lt.mpr hl]; grind
  · by_cases hr : p ≤ y <;> simp [tranche,hl,Rat.not_le.mp hl,hr] <;> grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
theorem jumps :
    MonoOn (fun p => 6*H.microPrice d p-gammaCF*H.allFees d p) := by
  intro x y hx hy
  let f := fun p => decide (H.rounded d x < p ∧ p ≤ H.rounded d y)
  have hh := H.occupied_bound d hx hy ((H.grid_prices d).unique.filter f) (by
    intro p hp
    obtain ⟨hm,he⟩ := List.mem_filter.mp hp
    exact ⟨hm,of_decide_eq_true he⟩)
  have he : H.allFees d y-H.allFees d x =
      rs ((H.prices d).filter f) (fun p => 2*p) := stepped (H.coarse_order' d _ _ hx hy)
  rw [← he] at hh
  exact (show ∀ a b x y g : Rat, g*(b-a) ≤ 6*(y-x) → 6*x-g*a ≤ 6*y-g*b by
    intros; grind) _ _ _ _ _ hh

variable {H d}
theorem Priced.gap_control (h : H.Priced d) :
    gammaCF*H.gaps d (H.allFees d) ≤ 24*H.Dstar d := by
  have hb := (H.paid_bounds h.toProtected h.nonneg (fun p hp => (h.each p hp).2)).2.2.2
  have hm := (H.micro_gaps d h.toProtected h.nonneg hb).2
  have hh := h.gaps_nonnegative h.nonneg (H.jumps d)
  rw [gaps,increments_diff] at hh
  exact (show ∀ m g p d : Rat, 0 ≤ 6*m-g*p → m ≤ 4*d → g*p ≤ 24*d by
    intros; grind) _ _ _ _ hh hm
end Instance.TrailSystem
end ConstrainedForest

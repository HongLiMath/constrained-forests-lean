import LayerFees
/-! Lipschitz bounds for the sum of the terminal steps. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal
variable {α : Type} {xs : List α} {f g w : α → Rat} {x y s t u v l r : Rat}

theorem gap_add (h : gap x y ≤ l) (k : gap s t ≤ r) : gap (x+s) (y+t) ≤ l+r := by
  rw [gap_le] at h k ⊢; grind
theorem gap_tri (x y z : Rat) : gap x z ≤ gap x y + gap y z := by
  have h := gap_le.mp (Rat.le_refl (a:=gap x y))
  have k := gap_le.mp (Rat.le_refl (a:=gap y z))
  rw [gap_le]; grind
theorem gap_chain (h : gap x y ≤ l) (k : gap y s ≤ r) : gap x s ≤ l+r :=
  Rat.le_trans (gap_tri x y s) (price_add h k)
theorem gap_sum (h : ∀ a ∈ xs, gap (f a) (g a) ≤ w a) :
    gap (rs xs f) (rs xs g) ≤ rs xs w := by
  rw [gap_le,← rs_sub,← rs_sub]
  exact ⟨rs_mono (fun a ha => (gap_le.mp (h _ ha)).1),rs_mono (fun a ha => (gap_le.mp (h _ ha)).2)⟩
theorem gap_shift (h : x ≤ l+y ∧ y ≤ l+x) : gap x y ≤ l := by rw [gap_le]; grind

def stack (ps : List Rat) (u t : Rat) := rs ps (fun p => ramp p u t)
def premium (ps : List Rat) (u : Rat) := rs ps (fun p => tranche p u)
def tollValue (ps : List Rat) (x u t : Rat) := x + stack ps u t

namespace Rounding.GridPrices
variable {ps : List Rat} {q : Phase} (h : GridPrices q ps)
include h

theorem stack_zero (u : Rat) : stack ps u 0 = premium ps u :=
  rs_congr (fun _ hp => ramp_zero (h.price _ hp).pos _)
theorem premium_zero : premium ps 0 = 0 := by
  apply rs_eq_zero
  intro p hp
  rw [tranche,if_neg (Rat.not_le.mpr (h.price _ hp).pos)]

theorem stack_step (u : Rat) (hst : s ≤ t) :
    stack ps u s ≤ stack ps u t ∧
    t-s+(stack ps u t-stack ps u s) ≤ primitive ps t - primitive ps s := by
  have ht := rs_mono (xs:=ps) (fun p hp => (ramp_step (h.price p hp).pos u hst).2)
  rw [rs_sub,rs_smul,rs_sub] at ht
  refine ⟨rs_mono (fun p hp => (ramp_step (h.price p hp).pos u hst).1),?_⟩
  unfold stack primitive; grind

theorem along_price (u : Rat) (he : gap x y ≤ gap s t) :
    gap (tollValue ps x u s) (tollValue ps y u t) ≤ gap (primitive ps s) (primitive ps t) := by
  apply Rat.le_trans (gap_add he (Rat.le_refl (a:=gap (stack ps u s) (stack ps u t))))
  by_cases ht : s ≤ t
  · have hh := h.stack_step u ht
    rw [gap,if_pos ht,gap,if_pos hh.1,gap,if_pos (h.monotone ht)]
    exact hh.2
  · have hs := Rat.le_of_lt (Rat.not_le.mp ht)
    have hh := h.stack_step u hs
    rw [gap_comm,gap_comm (stack ps u s),gap_comm (primitive ps s),
      gap,if_pos hs,gap,if_pos hh.1,gap,if_pos (h.monotone hs)]
    exact hh.2

theorem port_price (he : gap x y ≤ l) (hl : 0 ≤ l) (ht : t ≤ l)
    (hs : ∀ p ∈ ps, p ≤ 4*l ∨ (p ≤ u ↔ p ≤ v)) :
    gap (tollValue ps x u t) (tollValue ps y v 0) ≤ densityCap*l := by
  have hf := gap_sum (xs:=ps)
    (fun p hp => ramp_link (h.price p hp).pos ht (hs p hp))
  rw [rs_smul] at hf
  let b := fun p => decide (p ≤ 16*l)
  have ha := (h.filtered b).prefix (show 0 ≤ 16*l by grind)
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  rw [rs_filter] at ha
  apply Rat.le_trans (gap_add he hf)
  rw [cap_value]
  have aux : ∀ r z a : Rat, 1 ≤ r → 0 ≤ z → a ≤ 4*r*(16*z) →
      z+2*a ≤ 1024*r*z := by
    intro r z a hr hz _
    have := Rat.mul_le_mul_of_nonneg_right hr hz; grind
  exact aux _ _ _ crowded_one hl ha
end Rounding.GridPrices
end ConstrainedForest

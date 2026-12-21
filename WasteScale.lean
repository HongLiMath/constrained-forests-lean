import CoreWaste
/-! Numerical comparison of the rounding and rejection scales.
The estimates are kept symbolic, even at the very small constants. -/
set_option autoImplicit false
namespace ConstrainedForest

def wasteFactor := halfPow (70*L₂)
theorem gamma_power_le {k : Nat} (hk : 1 ≤ k) : gammaCF^k ≤ gammaCF := by
  unfold gammaCF
  rw [← hp_mul]
  exact hp_anti (by simpa using Nat.mul_le_mul_left gamExp hk)

theorem gamma_absorb :
    1100*gammaCF ≤ χ*(χ*wasteFactor) := by
  have hm : 1100*halfPow 11 ≤ 1 := by decide +kernel
  have ht := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (hp_pos (10*L₂+(10*L₂+70*L₂))))
  rw [Rat.one_mul,Rat.mul_assoc,← hp_add] at ht
  unfold χ wasteFactor
  rw [← hp_add,← hp_add]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 11 + (10*L₂+(10*L₂+70*L₂)) ≤ gamExp by decide +kernel)) (by decide +kernel)) ht

theorem bill_numbers {x W g D A B F : Rat} (hw : 0 ≤ W)
    (hd : D ≤ g^90*W) (ha : A ≤ 2*g^89*W)
    (hf : F ≤ 10*g*W + A) (hb : x*B ≤ 60*D+10*(10*g*W+A))
    (he : g^90 ≤ g) (hl : g^89 ≤ g) :
    A ≤ 2*g*W ∧ F ≤ 12*g*W ∧ x*B ≤ 180*g*W := by
  have := Rat.mul_le_mul_of_nonneg_right he hw
  have := Rat.mul_le_mul_of_nonneg_right hl hw
  grind

theorem waste_numbers {x z k A F B M R E U V : Rat} (hx : 0 < x) (hy : x ≤ 1)
    (hz : 0 ≤ z) (ha : A ≤ 2*z) (hf : F ≤ 12*z) (hb : x*B ≤ 180*z)
    (hm : 0 ≤ M) (hr : 0 ≤ R) (he : B = M+R)
    (hd : x*E ≤ 2*R) (hu : U ≤ A+(M+E)) (hv : V ≤ F+M+4*R)
    (hk : 1100*z ≤ x*(x*k)) : U+V ≤ k := by
  have h0 := Rat.le_of_lt hx
  have h1 := Rat.mul_le_mul_of_nonneg_left hu h0
  have h2 := Rat.mul_le_mul_of_nonneg_left hv h0
  have h3 := Rat.mul_le_mul_of_nonneg_left ha h0
  have h4 := Rat.mul_le_mul_of_nonneg_left hf h0
  have h5 := Rat.mul_le_mul_of_nonneg_right hy hz
  have h6 := Rat.mul_le_mul_of_nonneg_right hy hm
  have h7 := Rat.mul_le_mul_of_nonneg_right hy hr
  have hu' : x*(U+V) ≤ 14*z + 6*B := by grind
  have h8 := Rat.mul_le_mul_of_nonneg_left hu' h0
  apply Rat.le_of_mul_le_mul_left _ hx
  apply Rat.le_of_mul_le_mul_left _ hx
  grind

namespace Instance.TrailSystem.Placed
open Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    (h : H.Placed d y) (hb : H.Dstar d ≤ gammaCF^90*H.massCost)
include h hb
theorem budget_numbers :
    H.asideCost d ≤ 2*gammaCF*H.massCost ∧ H.allForeign d ≤ 12*gammaCF*H.massCost ∧
      χ*H.allBill d ≤ 180*gammaCF*H.massCost :=
  bill_numbers mass_nn hb (h.aside_small hb) h.sum_foreign h.overall_bills
    (gamma_power_le (by decide +kernel)) (gamma_power_le (by decide +kernel))

theorem core_waste : H.waste d ≤ wasteFactor*H.massCost := by
  obtain ⟨ha,hf,hh⟩ := h.budget_numbers hb
  rw [Rat.mul_assoc] at ha hf
  rw [Rat.mul_assoc (180:Rat)] at hh
  have hm := Rat.mul_le_mul_of_nonneg_right gamma_absorb (mass_nn (H:=H))
  rw [Rat.mul_assoc (1100:Rat),Rat.mul_assoc χ,Rat.mul_assoc χ] at hm
  exact waste_numbers chi_pos chi_le_one (Rat.mul_nonneg (Rat.le_of_lt gamma_pos) mass_nn)
    ha hf hh many_total_nn h.borders_nn bill_split h.total_drops h.omitted_bound h.fund_sum hm
end Instance.TrailSystem.Placed

namespace Instance.Site.Focus
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : Off.SplitOne}
theorem core_waste (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader s)
    (hi : w.Listed v b) :
    (w.trails v cut s).waste (w.nowD v) ≤ wasteFactor*w.W v cut := by
  have hh := (h.placed hm hs).core_waste (h.Dstar_bound hm hs hi)
  rwa [h.trails_cost hs cut] at hh
end Instance.Site.Focus
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Focus.core_waste

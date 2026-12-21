import ShopLoop
import Deficit
/-! The final tree cannot consist of just one zero-distance site.
The discount and the close incumbent bound all early losses. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem small_gamma_ratio :
    11000*(lambdaCF/gammaCF) ≤ 1 ∧ 10000*(lambdaCF/gammaCF) ≤ gammaCF^90 := by
  have he : lambdaCF/gammaCF = halfPow (99*gamExp) := by
    have h1 : halfPow (99*gamExp)*gammaCF = lambdaCF := by
      unfold lambdaCF gammaCF
      rw [← hp_add,show 99*gamExp+gamExp = lamExp by decide +kernel]
    have h2 : lambdaCF/gammaCF*gammaCF = lambdaCF :=
      Rat.div_mul_cancel (Rat.ne_of_gt gamma_pos)
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right
      (by rw [h1,h2]; exact Rat.le_refl) gamma_pos)
      (Rat.le_of_mul_le_mul_right (by rw [h1,h2]; exact Rat.le_refl) gamma_pos)
  rw [he]
  have hk := hp_anti (show 14+90*gamExp ≤ 99*gamExp by decide +kernel)
  rw [hp_add] at hk
  have hu : 10000*halfPow 14 ≤ 1 := by decide +kernel
  have hv := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt (hp_pos (90*gamExp)))
  rw [Rat.one_mul,Rat.mul_assoc] at hv
  unfold gammaCF
  rw [← hp_mul,Nat.mul_comm gamExp]
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 14 ≤ 99*gamExp by decide +kernel)) (by decide +kernel)) (by decide +kernel),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hk (by decide +kernel)) hv⟩

theorem discount_drop {g pre l j F : Rat} (hg : 0 < g) (hs : 11000*g ≤ 1)
    (hp : 0 ≤ pre) (hb : pre ≤ (1-g)*(l-j)) (hf : F ≤ pre+j) :
    pre ≤ l-j ∧ g*(l-j) ≤ l-F := by
  have h1 : 0 < 1-g := by grind
  have h2 : 0 ≤ l-j := by
    apply Rat.le_of_mul_le_mul_left _ h1
    rw [Rat.mul_zero]
    exact Rat.le_trans hp hb
  have := Rat.mul_nonneg (Rat.le_of_lt hg) h2
  grind

theorem scaled_discount {l g y z : Rat} (hl : 0 < l) (hg : 0 < g) (hs : 11000*g ≤ 1)
    (hy : 0 < y) (hz : g*z ≤ 211*l*y) :
    l*y ≤ l/g*y ∧ z ≤ 211*(l/g)*y := by
  have hm : l/g*g = l := Rat.div_mul_cancel (Rat.ne_of_gt hg)
  have h1 := Rat.mul_le_mul_of_nonneg_right (show g ≤ 1 by grind) (Rat.le_of_lt (Rat.mul_pos hl hy))
  have h2 := congrArg (fun a => a*y) hm
  dsimp only at h2
  constructor
  · apply Rat.le_of_mul_le_mul_left _ hg; grind
  · apply Rat.le_of_mul_le_mul_left _ hg; grind

theorem overall_small {l g Y W L p F T j k c r : Rat} (h : InitialTree l Y W L p F T)
    (hl : 0 < l) (hls : 11000*l ≤ 1) (hg : 0 < g) (hs : 11000*g ≤ 1)
    (hu : 11000*(l/g) ≤ 1) (hy : 0 < Y) (hT : 0 ≤ T) (hr : r ≤ 2+12*l)
    (hk : 0 ≤ k) (hk' : k ≤ p)
    (hc : 0 ≤ c) (he : c ≤ (1-g)*(L-j)) (hf : F ≤ c+j) :
    0 < j ∧ c ≤ L-j ∧ g*(L-j) ≤ L-F ∧
    deficit W j r k + c + k + gap W F + gap W j + T ≤ 10000*(l/g)*W := by
  obtain ⟨h0,h1⟩ := discount_drop hg hs hc he hf
  obtain ⟨h2,h3⟩ := scaled_discount hl hg hs hy (Rat.le_trans h1 h.gap)
  have h4 := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt hy)
  have hlY := Rat.mul_pos hl hy
  have hu' : 0 ≤ l/g := by
    apply Rat.le_of_mul_le_mul_right _ hg
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hg),Rat.zero_mul]; exact Rat.le_of_lt hl
  have h5 := Rat.mul_le_mul_of_nonneg_left h.smaller hu'
  have h6 := correct_upper hl hr hk
  have h7 := Rat.mul_le_mul_of_nonneg_left (h.remaining) (Rat.le_of_lt hl)
  have h8 := Rat.mul_le_mul_of_nonneg_left hk' (Rat.le_of_lt hl)
  have h9 := Rat.mul_le_mul_of_nonneg_right hls (Rat.le_of_lt hlY)
  have ht := Rat.mul_nonneg (Rat.le_of_lt hl) hT
  have h10 : 6*l*k ≤ l*Y := by grind
  have h11 : gap W F ≤ 421*l*Y := gap_le.mpr (by
    have := h.gap; have := h.initial; have := h.near; have := h.close; grind)
  have h12 : gap W j ≤ 210*l*Y+(L-j) := gap_le.mpr (by
    have := h.near; have := h.close; grind)
  have := h.treepos
  have := h.near
  have := h.remaining
  unfold deficit
  exact ⟨by grind,h0,h1,by grind⟩
end ConstrainedForest

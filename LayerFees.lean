import OuterNet
/-! The terminal surcharge has one step for each distinct coarse
level. Interpolate a step on the annulus around the source class. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal

theorem Rounding.GridPrices.prefix {q : Phase} {xs : List Rat} (h : GridPrices q xs)
    {t : Rat} (ht : 0 ≤ t) (he : ∀ p ∈ xs, p ≤ t) :
    rs xs id ≤ 4*crowded*t := by
  by_cases hx : xs = []
  · rw [hx,rs_nil]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt crowded_pos)) ht
  obtain ⟨p,hp,hm⟩ := top_bin hx
  have h1 := h.series (k:=((2*L₂:Nat):Int)) hm
    (fun r _ => Int.ofNat_le.mpr (resolution_bounds q (bin r)).2)
  have h2 := Rat.le_trans (Rat.le_of_lt (h.price p hp).data.range.1) (he p hp)
  rw [twoZ_add,twoZ_add,show twoZ 2 = 4 by decide +kernel] at h1
  apply Rat.le_trans h1
  rw [show ∀ x y : Rat, x*y*4=4*y*x by intros; grind]
  exact Rat.mul_le_mul_of_nonneg_left h2
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt crowded_pos))

def tranche (p u : Rat) := if p ≤ u then 2*p else 0
def ramp (p u t : Rat) := if p ≤ u then 2*p else 32*clipped (p/16) (p/8) t

variable {p u v t x y l : Rat}
theorem ramp_zero (hp : 0 < p) (u : Rat) : ramp p u 0 = tranche p u := by
  rw [ramp,clip_zero _ (band_position (Rat.le_of_lt hp)).1,Rat.mul_zero,tranche]
theorem ramp_full (hp : 0 < p) (ht : p/8 ≤ t) (u : Rat) : ramp p u t = 2*p := by
  have hh := band_position (Rat.le_of_lt hp)
  rw [ramp,clip_full hh.2.1 ht,hh.2.2]
  split
  · rfl
  · have := band_width p; grind

theorem ramp_range (hp : 0 < p) (u t : Rat) : 0 ≤ ramp p u t ∧ ramp p u t ≤ 2*p := by
  have hh := (band_position (Rat.le_of_lt hp)).2.1
  have := clip_range hh t
  have := band_width p
  rw [ramp]
  split <;> grind
theorem ramp_step (hp : 0 < p) (u : Rat) (he : x ≤ y) : ramp p u x ≤ ramp p u y ∧
    ramp p u y-ramp p u x ≤ 32*(clipped (p/16) (p/8) y-clipped (p/16) (p/8) x) := by
  have := (clip_step (band_position (Rat.le_of_lt hp)).2.1 he).1
  unfold ramp; split <;> grind

theorem ramp_swap (hp : 0 < p) (ht : p ≤ 8*t ∨ (p ≤ u ↔ p ≤ v)) :
    ramp p u t = ramp p v t := by
  rcases ht with ht|ht
  · have hh : p/8 ≤ t := by have := band_width p; grind
    rw [ramp_full hp hh,ramp_full hp hh]
  · simp only [ramp,ht]
theorem ramp_link (hp : 0 < p) (ht : t ≤ l) (hl : p ≤ 4*l ∨ (p ≤ u ↔ p ≤ v)) :
    gap (ramp p u t) (ramp p v 0) ≤ 2*(ind (decide (p ≤ 16*l))*p) := by
  by_cases he : p ≤ 16*l
  · rw [decide_eq_true he,ind_true,Rat.one_mul]
    have := ramp_range hp u t
    have := ramp_range hp v 0
    apply gap_le.mpr; grind
  · have hh := band_width p
    have hf := hl.resolve_left (by grind)
    have hn : t ≤ p/16 := by grind
    rw [ramp_swap hp (v:=v) (.inr hf),ramp_zero hp,ramp,clip_zero _ hn,Rat.mul_zero]
    change gap (tranche p v) (tranche p v) ≤ _
    rw [gap_diag,decide_eq_false he,ind_false,Rat.zero_mul,Rat.mul_zero]
    exact Rat.le_refl
end ConstrainedForest

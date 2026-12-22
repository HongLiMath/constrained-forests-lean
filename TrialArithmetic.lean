import RegionLinks
/-! Price and error inequalities for the objective of a bounded-arity trial. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem nominal_arith {p k s t v : Rat} (a : Bool) (hp : 0 < p) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hv : 2*v=2*(k-1)+(s-t)) :
    2*(if a then (k-1)*p else p*v) ≤ 2*((k-1)*p)+p*s ∧
    0 ≤ p*s ∧ p*s ≤ p*(s+t) := by
  have h1 := Rat.mul_nonneg (Rat.le_of_lt hp) hs
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hp) ht
  have h3 := congrArg (p * ·) hv
  dsimp only at h3
  split <;> grind

theorem whole_trial_arith {B E J c W F z w R S : Rat} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hW : 0 < W)
    (hc : 0 ≤ c) (he : 0 ≤ E) (hj : 0 ≤ J)
    (hi : E+J+c+gap W F+gap B W ≤ z*W)
    (hr : 2*R ≤ 2*B+E) (hs : S ≤ J) :
    c+(1+2*z)*R+(1+w)*S ≤ (1+10*z)*W ∧ W-F ≤ z*W := by
  have hh := (gap_le.mp (Rat.le_refl (a:=gap B W))).1
  have hf := (gap_le.mp (Rat.le_refl (a:=gap W F))).1
  have := gap_nonneg B W
  have := gap_nonneg W F
  have hg := Rat.mul_nonneg hz (Rat.le_of_lt hW)
  have hv : R ≤ W+z*W := by grind
  have hh1 := Rat.mul_le_mul_of_nonneg_left hv hz
  have hh2 := Rat.mul_le_mul_of_nonneg_right hz' hg
  have hh3 := Rat.mul_le_mul_of_nonneg_left hs hw
  have hh4 := Rat.mul_le_mul_of_nonneg_right hw' hj
  grind
end ConstrainedForest

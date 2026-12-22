import MergerScales
/-! Combining the estimates at their stated constants. All of the
inputs in this calculation have separate witnesses in the strip. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding

theorem initial_numbers {p B X E R N J A W Z p₀ z r c l g x m t a y d : Rat}
    (hw : 0 < W) (hm : 0 < m) (ha : 1 ≤ a) (_ht : 0 < t) (h0 : 0 ≤ r)
    (hp : p ≤ 2*p₀) (hpk : p₀ ≤ g*W) (hpc : X ≤ 8*c*W)
    (hb : 2*B ≤ 3*W) (he : E ≤ 24*y*W+2000000*m*W+50*a*p₀)
    (hr : R ≤ 63*E+5*r*B) (hn : N ≤ 2*x*W+1000000*m*W)
    (hj : J ≤ g*W+1000000*m*W) (hd : d ≤ 100*c*W)
    (hs : A ≤ g*W) (hv : r ≤ 12*l) (hc : c ≤ m)
    (hl : l ≤ m) (hg : g ≤ c) (hy : y ≤ m) (hx : x ≤ m)
    (hz : z ≤ m) (hhh : a*g ≤ m) (ha' : 200000000*m ≤ t)
    (hz' : Z = p + X + E + J + R + N + d + A + (z+c+r)*W) : Z ≤ t*W := by
  have hw' := Rat.le_of_lt hw
  have hwt := Rat.mul_le_mul_of_nonneg_right ha' hw'
  have hwm := Rat.mul_nonneg (Rat.le_of_lt hm) hw'
  have hwa := Rat.mul_le_mul_of_nonneg_right hhh hw'
  have hwp := Rat.mul_le_mul_of_nonneg_left hpk (show 0 ≤ a by grind)
  have hwg := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hg hc) hw'
  have hwc := Rat.mul_le_mul_of_nonneg_right hc hw'
  have hwl := Rat.mul_le_mul_of_nonneg_right hl hw'
  have hwy := Rat.mul_le_mul_of_nonneg_right hy hw'
  have hwx := Rat.mul_le_mul_of_nonneg_right hx hw'
  have hwz := Rat.mul_le_mul_of_nonneg_right hz hw'
  have hwr := Rat.mul_le_mul_of_nonneg_right hv hw'
  have hwb := Rat.mul_le_mul_of_nonneg_left hb h0
  grind

namespace Instance.TrailSystem
open Strata
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (s : I.Site)
    (W C F T : Rat)

def residue := C + root H.P d + gap W F + gap W (mst H.P d) + T

def errorList (o : Key I → Bool) :=
  H.peakFee d + gap (base (H.book d)) W + H.initError d M +
  H.Jex d M + H.badTotal d M (H.book d) + H.Jng d M + H.Jdir d o +
  H.residue d W C F T + (χ+lambdaC+H.overhead s)*W

structure InitialBounds : Prop where
  initial : Initial (H.coarseBott d) H.P (H.book d)
  positive : 0 < W
  pre : 0 ≤ C
  time : 0 ≤ T
  weight : rs (H.book d) Branch.weight ≤ 3*W
  gap_base : gap (base (H.book d)) W ≤ 8*lambdaC*W
  near_root : 0 ≤ H.rootError d M ∧ H.rootError d M ≤ 12*lambdaCF
  buffers : rs (H.book d) (H.buffered d) ≤ 10*μ*W
  errors : ∀ o, H.errorList d M s W C F T o ≤ ConstrainedForest.tolerance*W

variable {H d M s W C F T}
namespace Arena
variable (h : H.Arena d M s)
include h

theorem combined_error (hw : 0 < H.massCost)
    (hb : H.Dstar d ≤ gammaCF^90*H.massCost)
    (h0 : H.r₀ ≤ 2+12*lambdaCF)
    (hr : H.overhead s ≤ 12*lambdaCF)
    (hp : root H.P d ≤ gammaCF^90*H.massCost)
    (hc : gap (base (H.book d)) H.massCost ≤ 8*lambdaC*H.massCost)
    (hl : 2*base (H.book d) ≤ 3*H.massCost)
    (ha : H.residue d H.massCost C F T ≤ gammaCF^90*H.massCost)
    (hy : I.Tested s.y (H.conflictPass d M (H.book d))) (o : Key I → Bool) :
    H.errorList d M s H.massCost C F T o ≤ ConstrainedForest.tolerance*H.massCost :=
  initial_numbers hw outerFactor_pos crowded_one tolerance_pos h.overhead_nn
    h.placed.peak_bounds.2 hp hc hl (h.placed.error_estimate h.ready h0 hb)
    (h.bad_sum h.placed.coarse hy) (h.placed.gray_total h.ready hb)
    (h.placed.extra_total h.ready hb) (h.placed.dir_small o hb) ha hr lambdaC_outer
    lambda_outer gamma_to_lC gamma89_outer waste_outer chi_outer crowded_outer initial_absorb rfl

end Arena
end Instance.TrailSystem
end ConstrainedForest

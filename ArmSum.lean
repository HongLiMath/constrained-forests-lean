import ArmPotential
/-! The weighted variation paid outside the own core of a path. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding

theorem weighted_telescope {U c e x V : Rat}
    (h : V + ((2*(U*(c/2-e)-x)-0)-0) ≤ U*c) : V ≤ 2*x+2*U*e := by
  have hm := congrArg (fun a => U*a) (twice_half c)
  dsimp only at hm
  grind

theorem arm_total {q : Phase} {xs : List Rat} {t c e V : Rat}
    (h : GridPrices q xs) (ht : 0 ≤ t) (hk : t ≤ c/2-e) (hc : 0 < c)
    (he : let F := armReflect xs t c e
          V + (F c 0 - F 0 0) ≤ densityCap*c) :
    V ≤ 2*primitive xs t + 2*densityCap*e := by
  dsimp only [armReflect] at he
  rw [reflect_stop hc,reflect_start (Rat.le_of_lt hc),h.arm_zero ht hk] at he
  exact weighted_telescope he

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def armTile (j : Key I) (q : Tile I) :=
  let f := cappedPrice (H.prices d) (H.cutoff d j)
  gap (f (q.h₁ H.P d)) (f (q.h₂ H.P d))
def armSum (j : Key I) (p : Trail I) := rs (H.tiles d p) (H.armTile d j)

namespace Placed
variable {H d} {p : Trail I} {j : Key I} {y : I.Point} (h : H.Placed d y)
include h
theorem arm_sum (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true) :
    H.armSum d j p ≤ 2*primitive (H.prices d) (H.cutoff d j) +
      2*densityCap*H.excessLength d p := by
  have he := Rat.le_of_lt (lt_lt (h.cutoff_regular hj).hi (h.own_band hp hj ho).1)
  have hc := (own_iff.mp ho).1
  apply arm_total (grid_prices H d) (Rat.le_of_lt (h.cutoff_pos hj)) he (h.candidate_pos hp hc)
  dsimp only
  rw [← h.jump_terminal hp hc,armSum,← rs_add]
  have hl : rs (H.tiles d p) (fun q => densityCap*q.len) = densityCap*H.pathCost p := by
    rw [rs_smul,h.tiles_length hp]
  rw [← hl]
  apply rs_mono
  intro q hq
  obtain ⟨hx,hy⟩ := h.heights hp hq hc
  exact (h.positioned hp hq).arm hx hy (grid_prices H d) he (h.height_gap hp hq)

theorem weighted_ends (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true) :
    H.armSum d j p ≤ 2*endFactor*H.pathCost p + 2*densityCap*H.excessLength d p := by
  have ho := (green_iff.mp hg).2.1
  apply Rat.le_trans (h.arm_sum hp hj ho)
  apply Rat.add_le_add_right.mpr
  rw [Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (h.end_price hp hj ho)
    (Rat.mul_le_mul_of_nonneg_left (h.each _ hp).2 (Rat.le_of_lt endFactor_pos))) (by decide +kernel)
end Placed
end Instance.TrailSystem
end ConstrainedForest

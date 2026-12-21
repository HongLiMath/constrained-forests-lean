import Reflected
import TilePeak
/-! Variation in the candidate's own band beyond the two mandatory
passes. The reflected potential gives the bound directly on the grid. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
theorem admissible_band {s p c e g : Rat} (hs : 100*s ≤ p) (hp : 0 < p)
    (hg : 11000*g ≤ 1) (he : e ≤ g*p) (hl : e = c-p) :
    topBand s < c/2-e ∧ c ≤ 2*p := by
  have := Rat.mul_le_mul_of_nonneg_right hg (Rat.le_of_lt hp)
  have := (band_arith s).2
  have := twice_half c
  grind

theorem reflect_total {a b c e V : Rat} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ c/2-e) (hc : 0 < c)
    (h : let F := reflect c (c/2-e-(b-a)) (outsideHeight a b (c/2-e))
         V + (F c 0 - F 0 0) ≤ c) :
    V ≤ 2*(b-a) + 2*e := by
  dsimp only at h
  rw [reflect_start (Rat.le_of_lt hc),reflect_stop hc,outside_zero ha
    (Rat.le_trans ha (Rat.le_trans hab hb))] at h
  have := twice_half c
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def varTile (j : Key I) (p : Trail I) (q : Tile I) :=
  let f := H.edgePhi d j p q.edge
  variationBand (H.sigma d j) (topBand (H.sigma d j)) (f q.cell.x) (f q.cell.y)

def varSum (j : Key I) (p : Trail I) := rs (H.tiles d p) (H.varTile d j p)

variable {H d} {p : Trail I} {j : Key I} {q : Tile I} {y : I.Point}

theorem own_var (hs : 0 < H.sigma d j) (ho : H.own d j p = true) :
    H.varTile d j p q =
    variationBand (H.sigma d j) (topBand (H.sigma d j)) (q.h₁ H.P d) (q.h₂ H.P d) := by
  obtain ⟨h1,h2⟩ := band_range hs
  unfold varTile
  dsimp only [edgePhi]
  rw [own_phi ho,own_phi ho,variationBand,
    clip_cap (Rat.le_of_lt h1) (Rat.le_of_lt h2),clip_cap (Rat.le_of_lt h1) (Rat.le_of_lt h2)]
  rfl
namespace Placed
variable (h : H.Placed d y)
include h
theorem candidate_pos (hp : p ∈ H.G) (hc : H.candidate d p = true) : 0 < H.pathCost p :=
  lt_le (of_decide_eq_true hc).1 (h.each p hp).2
theorem own_band (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true) :
    topBand (H.sigma d j) < H.pathCost p/2-H.excessLength d p ∧
    H.pathCost p ≤ 2*H.keyPrice d p := by
  obtain ⟨hp',he⟩ := of_decide_eq_true (own_iff.mp ho).1
  exact admissible_band (h.own_bounds hp hj ho).2.2.2 hp' gamma_small he rfl

theorem own_variation (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true) :
    H.varSum d j p ≤ 2*(topBand (H.sigma d j)-H.sigma d j) + 2*H.excessLength d p := by
  have hc := (own_iff.mp ho).1
  have hs := h.sigma_pos hj
  have hab := Rat.le_of_lt (band_range hs).1
  have hb := Rat.le_of_lt (h.own_band hp hj ho).1
  apply reflect_total (Rat.le_of_lt hs) hab hb (h.candidate_pos hp hc)
  dsimp only
  rw [← h.jump_terminal hp hc,varSum,← rs_add]
  apply Rat.le_trans _ (show rs (H.tiles d p) Tile.len ≤ H.pathCost p from
    by rw [h.tiles_length hp]; exact Rat.le_refl)
  apply rs_mono
  intro q hq
  rw [own_var hs ho]
  obtain ⟨hx,hy⟩ := h.heights hp hq hc
  exact (h.positioned hp hq).variation hx hy hab hb (h.height_gap hp hq)
end Placed
end Instance.TrailSystem
end ConstrainedForest

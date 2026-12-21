import OwnVariation
/-! An own path has two necessary transitions and twice an integral
number of backwards transitions. General position is needed only to
locate each transition in the interior of a tile. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
variable {a b c e l u v x y z : Rat}

def wrong (c v x y s : Rat) := if v ≤ c/2 then decide (s < x) && !decide (s < y)
  else decide (s < y) && !decide (s < x)
def countPotential (c s : Rat) := reflect c 1 (fun x => below x s)
theorem least_level (hz : z < b) : decide (z < least a b) = decide (z < a) := by
  unfold least
  split
  · rfl
  next h => rw [decide_eq_true hz,decide_eq_true (lt_lt hz (Rat.not_le.mp h))]

theorem Positioned.over_count (h : Positioned c u v l) (hx : Heights c e u x)
    (hy : Heights c e v y) (hz : z < c/2-e) :
    ind (over x y z) = (countPotential c z v y - countPotential c z u x) + 2*ind (wrong c v x y z) := by
  have hm : ∀ t, c/2-e ≤ t → below t z = 1 := by
    intro t ht
    rw [below,decide_eq_true (lt_le hz ht),ind_true]
  rw [countPotential,h.change hx hy hm]
  unfold over wrong below
  split <;> cases decide (z < x) <;> cases decide (z < y) <;> decide +kernel

theorem count_ends (hc : 0 < c) (hz : 0 ≤ z) :
    countPotential c z c 0 - countPotential c z 0 0 = 2 := by
  rw [countPotential,reflect_start (Rat.le_of_lt hc),reflect_stop hc]
  simp only [below,decide_eq_false (Rat.not_lt.mpr hz),ind_false]
  decide +kernel

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def crossing (j : Key I) (p : Trail I) (s : Rat) (q : Tile I) :=
  let f := H.edgePhi d j p q.edge
  over (f q.cell.x) (f q.cell.y) s
def backwards (p : Trail I) (s : Rat) (q : Tile I) :=
  wrong (H.pathCost p) q.last (q.h₁ H.P d) (q.h₂ H.P d) s
def crossCount (j : Key I) (p : Trail I) (s : Rat) :=
  rs (H.tiles d p) (fun q => ind (H.crossing d j p s q))
def backCount (p : Trail I) (s : Rat) :=
  ((H.tiles d p).filter (H.backwards d p s)).length

variable {H d} {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point}
theorem own_cross (ho : H.own d j p = true) (hz : z < ceilingBand (H.sigma d j)) :
    H.crossing d j p z q = over (q.h₁ H.P d) (q.h₂ H.P d) z := by
  unfold crossing; dsimp only [edgePhi]
  rw [own_phi ho,own_phi ho,over,least_level hz,least_level hz]
  rfl

namespace Placed
variable (h : H.Placed d y)
include h
theorem own_parity (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true)
    (h0 : H.sigma d j ≤ z) (hz : z < topBand (H.sigma d j)) :
    H.crossCount d j p z = 2 + 2*(H.backCount d p z:Rat) := by
  have hc := (own_iff.mp ho).1
  have hm := lt_lt hz (h.own_band hp hj ho).1
  have hf := lt_lt hz (band_range (h.sigma_pos hj)).2
  have hx := h.sigma_pos hj
  have ha := count_ends (h.candidate_pos hp hc) (Rat.le_trans (Rat.le_of_lt hx) h0)
  have he : H.crossCount d j p z = rs (H.tiles d p) (fun q =>
      q.jump H.P d (countPotential (H.pathCost p) z) + 2*ind (H.backwards d p z q)) := by
    apply rs_congr
    intro q hq
    rw [own_cross ho hf]
    have hh := h.heights hp hq hc
    exact (h.positioned hp hq).over_count hh.1 hh.2 hm
  rw [he,rs_add,h.jump_terminal hp hc,ha,rs_smul,rs_ind]
  rfl

theorem count_cases (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true)
    (h0 : H.sigma d j ≤ z) (hz : z < topBand (H.sigma d j)) :
    H.crossCount d j p z = 2 ∨ 4 ≤ H.crossCount d j p z := by
  rw [h.own_parity hp hj ho h0 hz]
  cases H.backCount d p z with
  | zero => left; simp
  | succ n =>
    right
    have h1 : (1:Rat) ≤ (↑(n+1):Rat) := Rat.natCast_le_natCast.mpr (show (1:Nat) ≤ n+1 by omega)
    exact (show ∀ m : Rat, 1 ≤ m → 4 ≤ 2 + 2*m by intros; grind) _ h1
end Placed
end Instance.TrailSystem
end ConstrainedForest

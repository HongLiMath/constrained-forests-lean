import TileCover
/-! All foreign physical length on a candidate is charged to two
short end intervals. A copy, including a repeated visit, is counted once. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

def window (c r u : Rat) (_ : Rat) := least u r - least (c-u) r
variable {c r u v l x y : Rat}

theorem window_mono (h : u ≤ v) :
    0 ≤ window c r v y - window c r u x := by
  have := (least_step h r).1
  have := (least_step (show c-v ≤ c-u by grind) r).1
  unfold window; grind

theorem window_span (hr : 0 ≤ r) (c : Rat) :
    window c r c 0 - window c r 0 0 ≤ 2*r := by
  have he : least 0 r = 0 := if_pos hr
  unfold window
  rw [show c-c=0 by grind,he,show c-0=c by grind]
  have := least_right c r
  grind

theorem Positioned.window_charge (h : Positioned c u v l)
    (ha : least u (c-u) ≤ r) (hb : least v (c-v) ≤ r) :
    l ≤ window c r v y - window c r u x := by
  have he := h.order
  have hh := twice_half c
  have hs := h.side
  rw [h.length]
  unfold window
  have ht : v ≤ r ∨ c-u ≤ r := by
    unfold least at ha hb
    split at ha <;> split at hb <;> grind
  rcases ht with ht|ht
  · have := (least_step (show c-v ≤ c-u by grind) r).1
    rw [show least v r = v from if_pos ht,show least u r = u from if_pos (Rat.le_trans he ht)]
    grind
  · have := (least_step he r).1
    rw [show least (c-u) r = c-u from if_pos ht,
      show least (c-v) r = c-v from if_pos (by grind)]
    rw [show least v r - (c-v) - (least u r - (c-u)) = (v-u)+(least v r-least u r) by grind]
    exact (show ∀ z x y : Rat, x ≤ y → z ≤ z+(y-x) by intros; grind) _ _ _ this

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {q : Tile I} {j : Key I}
namespace Placed
variable (h : H.Placed d y)
include h
theorem all_foreign (hp : p ∈ H.G) :
    rs (H.groups d) (H.foreignTotal d p) ≤ H.pathCost p := by
  rw [← h.tiles_length hp]
  unfold foreignTotal
  rw [rs_swap]
  apply rs_mono
  intro q hq
  exact one_charge h.groups_nodup _ (h.tile_len hp hq)
    (fun j _ => (h.foreign_nonneg hp hq j).2) (h.foreign_unique hp hq)

theorem tile_window (hp : p ∈ H.G) (hc : H.candidate d p = true)
    (hq : q ∈ H.tiles d p) :
    rs (H.groups d) (H.foreignLen d p q) ≤
      q.jump H.P d (window (H.pathCost p) (5*gammaCF*H.keyPrice d p)) := by
  have hs := h.positioned hp hq
  refine one_charge h.groups_nodup _ (window_mono hs.order) ?_ (h.foreign_unique hp hq)
  intro j hj
  by_cases hl : H.foreignLen d p q j = 0
  · rw [hl]; exact window_mono hs.order
  obtain ⟨ho,he⟩ := foreign_active hl
  obtain ⟨ha,hb⟩ := of_decide_eq_true he
  have hi := (mem_tiles.mp hq).1
  obtain ⟨hx,hx'⟩ := h.tile_range hp hq (h.on_first hp hq)
  obtain ⟨hy,hy'⟩ := h.tile_range hp hq (h.on_last hp hq)
  have h1 := (h.edge_foreign hj hp hi hx hx' ha hc ho).2
  have h2 := (h.edge_foreign hj hp hi hy hy' hb hc ho).2
  exact Rat.le_trans (h.foreign_nonneg hp hq j).2 (hs.window_charge h1 h2)

theorem candidate_foreign (hp : p ∈ H.G) (hc : H.candidate d p = true) :
    rs (H.groups d) (H.foreignTotal d p) ≤ 10*gammaCF*H.keyPrice d p := by
  let r := 5*gammaCF*H.keyPrice d p
  have hr : 0 ≤ r := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt gamma_pos)) (h.each _ hp).1
  unfold foreignTotal
  rw [rs_swap]
  apply Rat.le_trans (rs_mono (fun _ hq => h.tile_window hp hc hq))
  rw [h.jump_terminal hp hc]
  exact Rat.le_trans (window_span hr _) ((show ∀ g p : Rat,
    2*(5*g*p) ≤ 10*g*p by intros; grind) _ _)

theorem total_foreign (hp : p ∈ H.G) :
    rs (H.groups d) (H.foreignTotal d p) ≤ 10*gammaCF*H.pathCost p +
      (if H.candidate d p then 0 else H.pathCost p) := by
  have hm : 0 ≤ 10*gammaCF := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt gamma_pos)
  split
  next hc =>
    rw [Rat.add_zero]
    exact Rat.le_trans (h.candidate_foreign hp hc) (Rat.mul_le_mul_of_nonneg_left (h.each _ hp).2 hm)
  · have he := Rat.mul_nonneg hm (I.trail_nn H.K p)
    exact Rat.le_trans (h.all_foreign hp)
      ((show ∀ x a : Rat, 0 ≤ a → x ≤ a+x by intros; grind) _ _ he)
end Placed
end Instance.TrailSystem
end ConstrainedForest

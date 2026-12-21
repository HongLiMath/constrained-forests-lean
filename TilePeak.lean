import TileFacts
import Clipped
/-! On a subdivided copy a single terminal realizes the depth on
the entire closed segment, and the change in depth equals the length. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Piecewise
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {q : Tile I} {s t : Rat}

theorem Tile.on₁ (h : q.cell.x ≤ q.cell.y) : On q.cell q.cell.x := ⟨Rat.le_refl,h⟩
theorem Tile.on₂ (h : q.cell.x ≤ q.cell.y) : On q.cell q.cell.y := ⟨h,Rat.le_refl⟩

namespace Placed
variable (h : H.Placed d y)
include h
theorem on_first (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) : On q.cell q.cell.x :=
  Tile.on₁ (h.tile_info hp hq).2.2.1.order
theorem on_last (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) : On q.cell q.cell.y :=
  Tile.on₂ (h.tile_info hp hq).2.2.1.order

theorem tile_peak (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    (∀ t, On q.cell t → q.height H.P d t = t+depth H.P (d q.edge.x)) ∨
    (∀ t, On q.cell t → q.height H.P d t = q.edge.len-t+depth H.P (d q.edge.y)) := by
  have hc := (h.tile_info hp hq).2.2.1
  have he := hc.clear _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases he with he | he
  · right
    intro t ht
    rw [Tile.height,Tile.profile,atLeg,depth_along h.exists_term]
    exact apex_after (Rat.le_trans he ht.1)
  · left
    intro t ht
    rw [Tile.height,Tile.profile,atLeg,depth_along h.exists_term]
    exact apex_before (Rat.le_trans ht.2 he)

theorem tile_nearest (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    ∃ a, H.P a = true ∧ ∀ t, On q.cell t → q.height H.P d t = q.profile d t a := by
  rcases h.tile_peak hp hq with he|he
  · obtain ⟨a,ha,he',_⟩ := nearest h.exists_term (d q.edge.x)
    refine ⟨a,ha,fun t ht => Rat.le_antisymm (depth_le _ ha) ?_⟩
    rw [he t ht,he']
    exact least_left _ _
  · obtain ⟨a,ha,he',_⟩ := nearest h.exists_term (d q.edge.y)
    refine ⟨a,ha,fun t ht => Rat.le_antisymm (depth_le _ ha) ?_⟩
    rw [he t ht,he']
    exact least_right _ _

theorem tile_gap (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hs : On q.cell s)
    (ht : On q.cell t) (he : s ≤ t) : gap (q.height H.P d s) (q.height H.P d t) = t-s := by
  have aux : ∀ a b : Rat, gap (s+a) (t+a) = t-s ∧ gap (b-s+a) (b-t+a) = t-s := by
    intro a b
    constructor
    · rw [gap,if_pos (Rat.add_le_add_right.mpr he)]; grind
    · rw [gap_comm,gap,if_pos (Rat.add_le_add_right.mpr (show b-t ≤ b-s by grind))]; grind
  rcases h.tile_peak hp hq with hh|hh <;> rw [hh s hs,hh t ht]
  · exact (aux _ 0).1
  · exact (aux _ _).2

theorem height_gap (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    gap (q.h₁ H.P d) (q.h₂ H.P d) = q.len := by
  have ht := (h.tile_info hp hq).2.2.1
  exact (h.tile_gap hp hq (h.on_first hp hq) (h.on_last hp hq) ht.order).trans ht.size.symm

theorem heights (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hc : H.candidate d p = true) :
    Heights (H.pathCost p) (H.excessLength d p) q.first (q.h₁ H.P d) ∧
    Heights (H.pathCost p) (H.excessLength d p) q.last (q.h₂ H.P d) :=
  ⟨h.height_bounds hp hq hc (h.on_first hp hq),h.height_bounds hp hq hc (h.on_last hp hq)⟩
end Placed
end ConstrainedForest.Instance.TrailSystem

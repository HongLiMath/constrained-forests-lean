import TileSum
/-! Each tile is on one side of the midpoint and one side of the
depth apex. This handles a midpoint that lies inside an original edge. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Piecewise
structure Positioned (c u v l : Rat) : Prop where
  init : 0 ≤ u
  stop : v ≤ c
  order : u ≤ v
  length : l = v-u
  side : v ≤ c/2 ∨ c/2 ≤ u
structure Heights (c e u x : Rat) : Prop where
  nn : 0 ≤ x
  upper : x ≤ least u (c-u)
  lower : least u (c-u) ≤ x + e

namespace Instance.TrailSystem
variable {I : Instance} (q : Tile I)
def Tile.h₁ (P : I.Cut) (d : Table I.n) := q.height P d q.cell.x
def Tile.h₂ (P : I.Cut) (d : Table I.n) := q.height P d q.cell.y
namespace Placed
variable {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {i : Leg I.Vertex} {u t : Rat} {q : Tile I}
    (h : H.Placed d y)
include h
theorem offset_range (hp : p ∈ H.G) (ho : H.OnTape p i u) :
    0 ≤ u ∧ u+i.len ≤ H.pathCost p := by
  obtain ⟨as,bs,he,rfl⟩ := ho.split
  have hs := h.ground hp
  rw [he] at hs
  have hb : 0 ≤ span bs := rs_nonneg (fun j hj =>
    (hs j (List.mem_append_right _ (List.mem_cons_of_mem _ hj))).nn)
  refine ⟨rs_nonneg (fun j hj => (hs j (List.mem_append_left _ hj)).nn),?_⟩
  rw [← h.length hp,he,span_append,span_cons]
  exact (show ∀ a b c : Rat, 0 ≤ c → a+b ≤ a+(b+c) by intros; grind) _ _ _ hb

theorem positioned (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    Positioned (H.pathCost p) q.first q.last q.len := by
  obtain ⟨ho,_,hc,hl,hr⟩ := h.tile_info hp hq
  obtain ⟨ha,hb⟩ := h.offset_range hp ho
  have hh := hc.clear _ List.mem_cons_self
  have aux : ∀ c u L s t : Rat, 0 ≤ u → u+L ≤ c → 0 ≤ s → t ≤ L → s ≤ t →
      avoids s t (c/2-u) → Positioned c (u+s) (u+t) (t-s) := by
    intro c u L s t _ _ _ _ hs he
    unfold avoids at he
    refine ⟨by grind,by grind,Rat.add_le_add_left.mpr hs,by grind,?_⟩
    grind
  unfold Tile.len
  rw [hc.size]
  exact aux _ _ _ _ _ ha hb hl hr hc.order hh

theorem tile_range (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (ht : On q.cell t) :
    0 ≤ t ∧ t ≤ q.edge.len := by
  have hi := (h.tile_info hp hq).2.2.2
  exact ⟨Rat.le_trans hi.1 ht.1,Rat.le_trans ht.2 hi.2⟩
theorem tile_len (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) : 0 ≤ q.len := by
  have he := h.positioned hp hq
  rw [he.length]
  exact (show ∀ a b : Rat, a ≤ b → 0 ≤ b-a by intros; grind) _ _ he.order

theorem height_bounds (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)
    (hc : H.candidate d p = true) (ht : On q.cell t) :
    Heights (H.pathCost p) (H.excessLength d p) (q.offset+t) (q.height H.P d t) := by
  obtain ⟨a,b,ha,hb,_⟩ := h.endpoints hp (of_decide_eq_true hc).1
  have he : label (I:=I) p = some (a,b) := label_iff.mpr ⟨ha,hb⟩
  obtain ⟨hl,hr⟩ := h.tile_range hp hq ht
  have hs := h.walk_sample hp he hc (mem_tiles.mp hq).1 hl hr
  refine ⟨depth_pos hs.profile h.exists_term,hs.arms.minimum,?_⟩
  have hk := hs.arms.shorter h.nonneg hs.profile
  change least (q.offset+t) (H.pathCost p-(q.offset+t)) ≤
    q.height H.P d t + (H.pathCost p - H.keyPrice d p)
  rw [key_label he]
  have aux : ∀ x c l z : Rat, x ≤ z+(l+(c-l)-H.fee d (a,b)) →
      x ≤ z+(c-H.fee d (a,b)) := by
    intro x c l z hf
    rw [show l+(c-l)=c by grind] at hf
    exact hf
  exact aux _ _ (q.offset+t) _ hk
end Placed
end Instance.TrailSystem
end ConstrainedForest

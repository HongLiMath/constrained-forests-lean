import Fragments
/-! Concatenation in traversal order, including at a subdivision
point in the middle of a leg. No assumption about simple paths. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β γ : Type}
theorem Walk.expand {R : Leg α → Prop} {S : Leg γ → Prop} {x z : α} {xs : List (Leg α)}
    (h : Walk R x xs z) (g : Rat → Leg α → List β) (f : β → List (Leg γ))
    (pt : α → γ) (u : Rat)
    (he : ∀ i, R i → ∀ w, Walk S (pt i.x) ((g w i).flatMap f) (pt i.y)) :
    Walk S (pt x) ((lay g u xs).flatMap f) (pt z) := by
  induction h generalizing u with
  | nil => exact .nil _
  | cons hi _ ih =>
    rw [lay,List.flatMap_append]
    exact (he _ hi _).append (ih _)

namespace Instance.TrailSystem
open Piecewise Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (p : Trail I)
def ordered (q : Tile I) := (H.pieces d p q).map Fragment.seg

theorem walk_in_leg (i : Leg I.Vertex) (u : Rat) (xs : List Rat) {s t : Rat}
    (hs : 0 ≤ s) (ht : t ≤ i.len) :
    Walk (fun _ => True) (leftPin p i u s)
      (((divide s t xs).map (Tile.mk (I:=I) i u)).flatMap (H.ordered d p)) (rightPin p i u t) := by
  induction xs generalizing s t with
  | nil =>
    rw [divide,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact H.piece_walk d p ⟨i,u,⟨s,t,t-s⟩⟩
  | cons a xs ih =>
    rw [divide]
    split
    next ha =>
      rw [List.map_append,List.flatMap_append]
      have hl := ih hs (Rat.le_trans (Rat.le_of_lt ha.2) ht)
      have hr := ih (Rat.le_trans hs (Rat.le_of_lt ha.1)) ht
      rw [Pin.join p i u (le_lt hs ha.1) (lt_le ha.2 ht)] at hl
      exact hl.append hr
    · exact ih hs ht

theorem walk_edge (i : Leg I.Vertex) (u : Rat) (_hi : 0 ≤ i.len) :
    Walk (fun _ => True) (.site i.x)
      ((H.tilesAt d p u i).flatMap (H.ordered d p)) (.site i.y) := by
  have he := H.walk_in_leg d p i u (H.nodesAt d p u i) Rat.le_refl Rat.le_refl
  rw [leftPin,if_pos rfl,rightPin,if_pos rfl] at he
  exact he

theorem parts_order : H.parts d p = (H.tiles d p).flatMap (H.ordered d p) := by
  rw [parts,fragments,List.map_flatMap]
  rfl

namespace Placed
variable {H d p} {y : I.Point} {k : Key I} (h : H.Placed d y)
include h
theorem reassemble (hp : p ∈ H.G) (hk : label (I:=I) p = some k) :
    Walk (fun _ => True) (.site k.1) (H.parts d p) (.site k.2) := by
  rw [parts_order]
  exact (h.walk hp hk).expand (H.tilesAt d p) (H.ordered d p) Pin.site 0
    (fun i hi u => H.walk_edge d p i u hi.nn)
end Placed
end Instance.TrailSystem
end ConstrainedForest

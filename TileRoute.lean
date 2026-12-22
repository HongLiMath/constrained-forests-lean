import SignedPath
/-! Suppressing the optional socket of a tile leaves a chain through
the original vertices, in the same traversal order as the marked copies. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Piecewise Kruskal Paint
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (p : Trail I)
abbrev TileRoute := Route (fun q : Tile I => q.source p) (fun q => q.target p)

theorem route_leg (i : Leg I.Vertex) (u : Rat) (xs : List Rat) {s t : Rat}
    (hs : 0 ≤ s) (ht : t ≤ i.len) :
    TileRoute p (leftPin p i u s) ((divide s t xs).map (Tile.mk (I:=I) i u))
      (rightPin p i u t) := by
  induction xs generalizing s t with
  | nil =>
    rw [divide,List.map_cons,List.map_nil]
    exact Route.cons (x:=fun q : Tile I => q.source p) (y:=fun q => q.target p)
      ⟨i,u,⟨s,t,t-s⟩⟩ (.nil _)
  | cons a xs ih =>
    rw [divide]
    split
    next ha =>
      rw [List.map_append]
      have hl := ih hs (Rat.le_trans (Rat.le_of_lt ha.2) ht)
      have hr := ih (Rat.le_trans hs (Rat.le_of_lt ha.1)) ht
      rw [Pin.join p i u (le_lt hs ha.1) (lt_le ha.2 ht)] at hl
      exact hl.append hr
    · exact ih hs ht

theorem route_one (i : Leg I.Vertex) (u : Rat) :
    TileRoute p (.site i.x) (H.tilesAt d p u i) (.site i.y) := by
  have he := route_leg p i u (H.nodesAt d p u i) Rat.le_refl Rat.le_refl
  rw [leftPin,if_pos rfl,rightPin,if_pos rfl] at he
  exact he

theorem route_chain {a b : I.Vertex} {is : List (Leg I.Vertex)}
    {R : Leg I.Vertex → Prop} (hw : Walk R a is b) (u : Rat) :
    TileRoute p (.site a) (lay (H.tilesAt d p) u is) (.site b) := by
  induction hw generalizing u with
  | nil => exact .nil _
  | cons _ _ ih => exact (H.route_one d p _ u).append (ih _)

variable {β : Type}
def tileScore (w : β → β → Rat) (C : Pin I → β) (q : Tile I) :=
  w (C (q.source p)) (C (q.target p))
theorem suppress {w : β → β → Rat} (hw : Charge w) (C : Pin I → β)
    (is : List (Leg I.Vertex)) (u : Rat) :
    rs is (fun i => w (C (.site i.x)) (C (.site i.y))) ≤
    rs (lay (H.tilesAt d p) u is) (tileScore p w C) := by
  induction is generalizing u with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    rw [rs_cons,lay,rs_append]
    exact price_add ((H.route_one d p i u).series C hw) (ih _)

variable {H d p} {y : I.Point} {k : Key I}
theorem Placed.tile_route (h : H.Placed d y) (hp : p ∈ H.G) (hk : label (I:=I) p = some k) :
    TileRoute p (.site k.1) (H.tiles d p) (.site k.2) := H.route_chain d p (h.walk hp hk) 0
end ConstrainedForest.Instance.TrailSystem

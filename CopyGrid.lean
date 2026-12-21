import ConePieces
import AtLevel
/-! Simultaneous subdivision on every occurrence. Include the
midpoint of the whole trail and the nearest-terminal switch of the edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Piecewise
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def depthPeak (i : Leg I.Vertex) :=
  apex i.len (depth H.P (d i.x)) (depth H.P (d i.y))
def copyLines (i : Leg I.Vertex) (j : Key I) :=
  coneLines i.len (depth H.P (d i.x)) (depth H.P (d i.y))
    (depth (H.footprint d j) (d i.x)) (depth (H.footprint d j) (d i.y)) (H.sigma d j)
def nodesAt (p : Trail I) (u : Rat) (i : Leg I.Vertex) :=
  (H.pathCost p/2-u) :: H.depthPeak d i ::
    (H.groups d).flatMap (fun j => Piecewise.crosses (H.copyLines d i j))
def divisions (p : Trail I) (u : Rat) (i : Leg I.Vertex) :=
  divide 0 i.len (H.nodesAt d p u i)

structure Tile (I : Instance) where
  edge : Leg I.Vertex
  offset : Rat
  cell : Leg Rat

def tilesAt (p : Trail I) (u : Rat) (i : Leg I.Vertex) :=
  (H.divisions d p u i).map fun c => Tile.mk (I:=I) i u c
def tiles (p : Trail I) := lay (H.tilesAt d p) 0 (H.tape p)

theorem nodesAt_length (p : Trail I) (u : Rat) (i : Leg I.Vertex) :
    (H.nodesAt d p u i).length = 36*(H.groups d).length + 2 := by
  have aux : ∀ js : List (Key I),
      (js.flatMap (fun j => Piecewise.crosses (H.copyLines d i j))).length = 36*js.length := by
    intro js; induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,crosses_length,ih,List.length_cons]
      change 6*6+36*js.length = _
      omega
  rw [nodesAt,List.length_cons,List.length_cons,aux]

variable {H d} {p : Trail I} {i : Leg I.Vertex} {u : Rat} {j : Key I} {c : Leg Rat}
    {q : Tile I} {y : I.Point}
theorem mem_tiles : q ∈ H.tiles d p ↔ H.OnTape p q.edge q.offset ∧
    q.cell ∈ H.divisions d p q.offset q.edge := by
  rw [tiles,mem_lay]
  constructor
  · rintro ⟨as,i,bs,he,hc⟩
    rw [Rat.zero_add] at hc
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hc
    exact ⟨⟨as,bs,he,rfl⟩,hm⟩
  · rintro ⟨⟨as,bs,he,hg⟩,hc⟩
    exact ⟨as,q.edge,bs,he,by rw [Rat.zero_add,← hg]; exact List.mem_map.mpr ⟨q.cell,hc,rfl⟩⟩

theorem fixed_order (hc : Cell (H.nodesAt d p u i) c) (hj : j ∈ H.groups d) :
    Fixed c (H.copyLines d i j) := by
  apply hc.fixed
  intro t ht
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj,ht⟩))

namespace Placed
variable (h : H.Placed d y)
include h
theorem tile_info (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    H.OnTape p q.edge q.offset ∧ H.Ground d q.edge ∧
    Cell (H.nodesAt d p q.offset q.edge) q.cell ∧ 0 ≤ q.cell.x ∧ q.cell.y ≤ q.edge.len := by
  obtain ⟨ho,hc⟩ := mem_tiles.mp hq
  have he := h.ground hp _ ho.mem
  exact ⟨ho,he,cell_of_mem he.nn hc⟩

theorem edge_fit (hj : j ∈ H.groups d) (hc : Cell (H.nodesAt d p u i) c) :
    Fits c (H.copyLines d i j) (H.edgePhi d j p i) := by
  apply (fits_coordinate (fixed_order hc hj) (H.own d j p)).congr
  intro t _
  unfold edgePhi phi nearDist atLeg
  rw [depth_along h.exists_term,depth_along (h.footprint_ne hj)]
  rfl

theorem tile_linear (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p) :
    Linear q.cell (H.edgePhi d j p q.edge) :=
  (h.edge_fit hj (h.tile_info hp hq).2.2.1).linear

theorem tile_side (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p) :
    (∀ t, On q.cell t → H.edgePhi d j p q.edge t ≤ H.sigma d j) ∨
    (∀ t, On q.cell t → H.sigma d j ≤ H.edgePhi d j p q.edge t) := by
  have hc := (h.tile_info hp hq).2.2.1
  exact (h.edge_fit hj hc).compare_const (fixed_order hc hj) (by simp [copyLines,coneLines])

theorem tiles_count (hp : p ∈ H.G) :
    (H.tiles d p).length ≤ (36*(H.groups d).length + 3)*(H.tape p).length := by
  have aux : ∀ (xs : List (Leg I.Vertex)) (u : Rat), (∀ i ∈ xs, H.Ground d i) →
      (lay (H.tilesAt d p) u xs).length ≤ (36*(H.groups d).length + 3)*xs.length := by
    intro xs; induction xs with
    | nil => simp [lay]
    | cons i xs ih =>
      intro u hs
      have he := linear_count (hs i List.mem_cons_self).nn (H.nodesAt d p u i)
      rw [H.nodesAt_length] at he
      have hf := ih (u+i.len) (fun _ hi => hs _ (List.mem_cons_of_mem _ hi))
      rw [lay,List.length_append,tilesAt,List.length_map,divisions,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
  exact aux _ _ (h.ground hp)
end Placed
end ConstrainedForest.Instance.TrailSystem

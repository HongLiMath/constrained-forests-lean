import ArmSum
/-! A subdivision point has a label on its copy. Original vertices keep
their original labels on all incident copies. A zero length leg still
has separate left and right ends. -/
set_option autoImplicit false
namespace ConstrainedForest
deriving instance DecidableEq for Leg
deriving instance DecidableEq for Off.Wire
namespace Instance.TrailSystem
open Kruskal Piecewise
inductive Pin (I : Instance) where
  | site (v : I.Vertex)
  | mid (p : Trail I) (i : Leg I.Vertex) (u t : Rat)
  deriving DecidableEq

variable {I : Instance}
abbrev LineSeg (I : Instance) := Leg (Pin I)
abbrev Lines (I : Instance) := List (LineSeg I)

def Pin.dist (d : Table I.n) : Pin I → I.Vertex → Rat
  | .site v => d v
  | .mid _ i _ t => atLeg (I:=I) d i t
def Pin.level (H : I.TrailSystem) (d : Table I.n) (j : Key I) : Pin I → Rat
  | .site v => H.vertexPhi d j v
  | .mid p i _ t => H.edgePhi d j p i t

def leftPin (p : Trail I) (i : Leg I.Vertex) (u t : Rat) : Pin I :=
  if t=0 then .site i.x else .mid p i u t
def rightPin (p : Trail I) (i : Leg I.Vertex) (u t : Rat) : Pin I :=
  if t=i.len then .site i.y else .mid p i u t
def Tile.source (q : Tile I) (p : Trail I) : Pin I := leftPin p q.edge q.offset q.cell.x
def Tile.target (q : Tile I) (p : Trail I) : Pin I := rightPin p q.edge q.offset q.cell.y
def Tile.whole (q : Tile I) (p : Trail I) : LineSeg I :=
  ⟨q.source p,q.target p,q.len⟩
def Tile.mark (q : Tile I) (p : Trail I) (t : Rat) : Pin I := .mid p q.edge q.offset t
def Tile.headSeg (q : Tile I) (p : Trail I) (t : Rat) : LineSeg I :=
  ⟨q.source p,q.mark p t,t-q.cell.x⟩
def Tile.tailSeg (q : Tile I) (p : Trail I) (t : Rat) : LineSeg I :=
  ⟨q.mark p t,q.target p,q.cell.y-t⟩

variable {H : I.TrailSystem} {d : Table I.n} {p : Trail I} {q : Tile I} {j : Key I}
    {i : Leg I.Vertex} {x : Pin I} {t u : Rat} {y : I.Point}

structure AtPin (H : I.TrailSystem) (d : Table I.n) (q : Tile I) (p : Trail I)
    (t : Rat) (x : Pin I) : Prop where
  onCell : On q.cell t
  distance : ∀ a, H.K a = true → x.dist d a = q.profile d t a
  level : ∀ j ∈ H.groups d, x.level H d j = H.edgePhi d j p q.edge t

theorem at_mark (p : Trail I) (ht : On q.cell t) : H.AtPin d q p t (q.mark p t) :=
  ⟨ht,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Pin.join (p : Trail I) (i : Leg I.Vertex) (u : Rat) (hs : 0 < t) (he : t < i.len) :
    rightPin p i u t = leftPin p i u t := by
  rw [rightPin,if_neg (Rat.ne_of_lt he),leftPin,if_neg (Rat.ne_of_gt hs)]

namespace Placed
variable (h : H.Placed d y)
include h
theorem at_source (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    H.AtPin d q p q.cell.x (q.source p) := by
  have hi := (mem_tiles.mp hq).1.mem
  rw [Tile.source,leftPin]
  split
  next he =>
    refine ⟨h.on_first hp hq,?_,?_⟩
    · intro a ha
      rw [he]; exact ((h.step_close (h.ground hp _ hi)).interval_left a ha).symm
    · intro j hj
      rw [he]; exact (h.edge_ends hp hi hj).1.symm
  · exact at_mark p (h.on_first hp hq)
theorem at_target (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    H.AtPin d q p q.cell.y (q.target p) := by
  have hi := (mem_tiles.mp hq).1.mem
  rw [Tile.target,rightPin]
  split
  next he =>
    refine ⟨h.on_last hp hq,?_,?_⟩
    · intro a ha
      rw [he]; exact ((h.step_close (h.ground hp _ hi)).interval_right a ha).symm
    · intro j hj
      rw [he]; exact (h.edge_ends hp hi hj).2.symm
  · exact at_mark p (h.on_last hp hq)
end Placed
end Instance.TrailSystem
end ConstrainedForest

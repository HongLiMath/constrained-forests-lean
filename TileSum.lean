import CopyGrid
/-! Summing exact differences across the copy grid, with a second
argument for the distance to a closest terminal. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type}

theorem sum_lay (g : Rat → Leg α → List β) (f : β → Rat) (t : Rat)
    (xs : List (Leg α)) (h : ∀ i ∈ xs, ∀ r, rs (g r i) f = i.len) :
    rs (lay g t xs) f = span xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons i xs ih =>
    rw [lay,rs_append,h _ List.mem_cons_self,ih _ (fun _ hi => h _ (List.mem_cons_of_mem _ hi))]
    rfl

theorem Walk.sum_lay {R : Leg α → Prop} {x y : α} {xs : List (Leg α)}
    (h : Walk R x xs y) (g : Rat → Leg α → List β) (f : β → Rat) (F : Rat → α → Rat)
    (t : Rat) (he : ∀ i, R i → ∀ r, rs (g r i) f = F (r+i.len) i.y - F r i.x) :
    rs (lay g t xs) f = F (t+span xs) y - F t x := by
  induction h generalizing t with
  | nil => rw [lay,rs_nil,span_nil,Rat.add_zero]; grind
  | cons hi _ ih =>
    rw [lay,rs_append,he _ hi,ih,span_cons,← Rat.add_assoc]; grind

namespace Instance.TrailSystem
open Kruskal Piecewise
variable {I : Instance}
namespace Tile
variable (q : Tile I)
def first := q.offset+q.cell.x
def last := q.offset+q.cell.y
def len := q.cell.len
def profile (d : Table I.n) (t : Rat) := atLeg (I:=I) d q.edge t
def height (P : I.Cut) (d : Table I.n) (t : Rat) := depth P (q.profile d t)
def jump (P : I.Cut) (d : Table I.n) (F : Rat → Rat → Rat) :=
  F q.last (q.height P d q.cell.y) - F q.first (q.height P d q.cell.x)
end Tile

variable {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {k : Key I} {i : Leg I.Vertex}
namespace Placed
variable (h : H.Placed d y)
include h
theorem tiles_length (hp : p ∈ H.G) : rs (H.tiles d p) Tile.len = H.pathCost p := by
  rw [← h.length hp]
  apply sum_lay
  intro i hi t
  rw [tilesAt,rs_map]
  change span (divide 0 i.len _) = i.len
  rw [span_divide (h.ground hp _ hi).nn]
  grind

theorem jump_edge (p : Trail I) (F : Rat → Rat → Rat) (hi : H.Ground d i) (u : Rat) :
    rs (H.tilesAt d p u i) (fun q => q.jump H.P d F) =
    F (u+i.len) (depth H.P (d i.y)) - F u (depth H.P (d i.x)) := by
  let z := fun t => F (u+t) (depth H.P (atLeg (I:=I) d i t))
  rw [tilesAt,rs_map]
  have he := (divides hi.nn (H.nodesAt d p u i)).telescope z
  have hc := (h.step_close hi).restrict h.contained
  unfold z atLeg at he
  rw [depth_agree h.exists_term hc.interval_right,depth_agree h.exists_term hc.interval_left,
    Rat.add_zero] at he
  exact he

theorem jump_sum (hp : p ∈ H.G) (hk : label (I:=I) p = some k) (F : Rat → Rat → Rat) :
    rs (H.tiles d p) (fun q => q.jump H.P d F) =
    F (H.pathCost p) (depth H.P (d k.2)) - F 0 (depth H.P (d k.1)) := by
  have he := (h.walk hp hk).sum_lay (H.tilesAt d p) (fun q => q.jump H.P d F)
    (fun t x => F t (depth H.P (d x))) 0 (fun _ hi => h.jump_edge p F hi)
  rw [Rat.zero_add,h.length hp] at he
  exact he
theorem jump_terminal (hp : p ∈ H.G) (hc : H.candidate d p = true) (F : Rat → Rat → Rat) :
    rs (H.tiles d p) (fun q => q.jump H.P d F) = F (H.pathCost p) 0 - F 0 0 := by
  obtain ⟨a,b,ha,hb,ha',hb',_⟩ := h.endpoints hp (of_decide_eq_true hc).1
  rw [h.jump_sum hp (k:=(a,b)) (label_iff.mpr ⟨ha,hb⟩)]
  dsimp
  rw [h.zero_terminal ha',h.zero_terminal hb']
end Placed
end Instance.TrailSystem
end ConstrainedForest

import Junctions
/-! Actual physical subintervals, each labeled with its open side. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Piecewise
structure Fragment (I : Instance) where
  side : Option (Key I)
  seg : LineSeg I

variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def pieces (p : Trail I) (q : Tile I) : List (Fragment I) :=
  match H.splitter d p q with
  | none => [⟨H.sector d (q.source p),q.whole p⟩]
  | some j =>
    let t := H.interfaceAt d j p q
    [⟨H.sector d (q.source p),q.headSeg p t⟩,⟨H.sector d (q.target p),q.tailSeg p t⟩]

def fragments (p : Trail I) := (H.tiles d p).flatMap (H.pieces d p)
def parts (p : Trail I) := (H.fragments d p).map Fragment.seg
def Follows (p : Trail I) (q : Tile I) (s : LineSeg I) :=
  ∃ l r : Rat, H.AtPin d q p l s.x ∧ H.AtPin d q p r s.y ∧ l ≤ r ∧ s.len = r-l

structure CorrectPiece (p : Trail I) (q : Tile I) (a : Fragment I) : Prop where
  interval : H.Follows d p q a.seg
  outer : a.side = none → H.sector d a.seg.x = none ∧ H.sector d a.seg.y = none
  inner : ∀ j, a.side = some j → j ∈ H.retained d ∧ H.coversTile d p q j = true

theorem piece_walk (p : Trail I) (q : Tile I) :
    Walk (fun _ => True) (q.source p) ((H.pieces d p q).map Fragment.seg) (q.target p) := by
  rw [pieces]; split
  · exact Walk.one (R:=fun _ => True) (i:=q.whole p) trivial
  · rename_i j _
    let t := H.interfaceAt d j p q
    exact (Walk.one (R:=fun _ => True) (i:=q.headSeg p t) trivial).append
      (Walk.one (R:=fun _ => True) (i:=q.tailSeg p t) trivial)

variable {H d} {p : Trail I} {q : Tile I} {j : Key I} {a : Fragment I} {y : I.Point}
theorem Follows.nn {s : LineSeg I} (h : H.Follows d p q s) : 0 ≤ s.len := by
  obtain ⟨l,r,_,_,he,hf⟩ := h
  rw [hf]; grind

namespace Placed
variable (h : H.Placed d y)
include h
theorem piece_spec (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (ha : a ∈ H.pieces d p q) :
    H.CorrectPiece d p q a := by
  have hl := h.at_source hp hq
  have hr := h.at_target hp hq
  rw [pieces] at ha
  split at ha
  next he =>
    obtain rfl := List.mem_singleton.mp ha
    have hs := (h.tile_info hp hq).2.2.1
    exact ⟨⟨_,_,hl,hr,hs.order,hs.size⟩,
      fun hh => ⟨hh,(h.no_split_sector hp hq he).symm.trans hh⟩,
      fun _ hh => ⟨(sector_found hh).1,h.sector_cover hp hq hl hh⟩⟩
  next j he =>
    have hx := h.at_socket hp hq he
    have hu := h.socket_out hp hq he
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨⟨_,_,hl,hx,hx.onCell.1,rfl⟩,fun hh => ⟨hh,hu⟩,
        fun _ hh => ⟨(sector_found hh).1,h.sector_cover hp hq hl hh⟩⟩
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨⟨_,_,hx,hr,hx.onCell.2,rfl⟩,fun hh => ⟨hu,hh⟩,
        fun _ hh => ⟨(sector_found hh).1,h.sector_cover hp hq hr hh⟩⟩

theorem pieces_sum (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    rs (H.pieces d p q) (fun a => a.seg.len) = q.len := by
  rw [pieces]; split
  · rw [rs_cons,rs_nil,Rat.add_zero]; rfl
  · rename_i j _
    have hs := (h.tile_info hp hq).2.2.1.size
    rw [rs_cons,rs_cons,rs_nil,Rat.add_zero]
    change (H.interfaceAt d j p q-q.cell.x) + (q.cell.y-H.interfaceAt d j p q) = q.cell.len
    rw [hs]; grind

theorem parts_length (hp : p ∈ H.G) : span (H.parts d p) = H.pathCost p := by
  rw [span,parts,rs_map,fragments,rs_flat,← h.tiles_length (d:=d) hp]
  exact rs_congr (fun _ hq => h.pieces_sum hp hq)

theorem fragment_spec (hp : p ∈ H.G) (ha : a ∈ H.fragments d p) :
    ∃ q ∈ H.tiles d p, H.CorrectPiece d p q a := by
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp ha
  exact ⟨q,hq,h.piece_spec hp hq hm⟩
end Placed
end ConstrainedForest.Instance.TrailSystem

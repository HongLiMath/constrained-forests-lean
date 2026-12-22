import CombinePieces
/-! Construction of long blocks for every chain at one merger. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def intervals (W : Strand I) :=
  longSpans W.flatten.length (H.goodGate d M q W) chainSize
def pathTiles (W : Strand I) := (H.intervals d M q W).map (cutTile (H.beforeGate d M q W))
def blocks := (H.strands d M xs q N).flatMap (H.pathTiles d M q)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}
namespace Line
variable (w : H.Line d M xs q N W) (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
include w h hm hl

theorem tiled : Tiled W.flatten.length (H.goodGate d M q W) chainSize (H.intervals d M q W) :=
  (w.gaps h hm hl).tile chain_long

theorem tile_spec : Pieces W.flatten (H.pathTiles d M q W) ∧
    (H.pathTiles d M q W).flatten.length = spanMass (H.intervals d M q W) :=
  (w.tiled h hm hl).tiles (w.gaps h hm hl) w.gate_order

theorem tile_sizes : chainSize * (H.pathTiles d M q W).length ≤ (H.pathTiles d M q W).flatten.length ∧
    W.flatten.length ≤ (H.pathTiles d M q W).flatten.length + 8*(chainSize+10) := by
  rw [(w.tile_spec h hm hl).2,pathTiles,List.length_map]
  exact ⟨(w.tiled h hm hl).mass,(w.tiled h hm hl).tails⟩
end Line

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

include hb
omit hb in
theorem path_pieces (xs : List (Link I)) :
    Pieces q.kids ((H.strands d M xs q N).map List.flatten) := by
  have hp := h.position_family hm hq hn xs
  have hr := h.strand_cover hm hq hn xs
  exact hp.pieces.nested (hr.toGrouping.pieces.enlarge (Subfamily.filtered hp.unique _))

theorem block_pieces (xs : List (Link I)) :
    Pieces q.kids (H.blocks d M xs q N) :=
  (h.path_pieces hm hq hn xs).concat (fun _ hw =>
    ((h.strand_spec hm hq hn hb hw).tile_spec h hm (h.coarse.member _ hq).2.1).1)

end Placed
end ConstrainedForest.Instance.TrailSystem

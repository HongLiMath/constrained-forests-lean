import BracketRow
import FillGaps
/-! The first child survives, so the residual top is a legal merger. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def blockRows : List (I.Cut × Book I.n) :=
  ((H.omitted d M xs q N).map fun A => (A,[])) ++
  (H.strands d M xs q N).flatMap fun W =>
    (H.intervals d M q W).map (H.blockEntry d M q W)

def bigTop : Branch I.n := ⟨q.top,(H.blockRows d M xs q N).map Prod.fst,q.p⟩
def bigPlan := H.bigTop d M xs q N :: (H.blockRows d M xs q N).flatMap Prod.snd

theorem top_children : (H.bigTop d M xs q N).kids =
    (withSingles q.kids (H.blocks d M xs q N)).map unite := by
  simp only [bigTop,blockRows,withSingles,blocks,omitted,List.map_append,List.map_map,
    Function.comp_def,unite_single,List.map_flatMap,pathTiles,blockEntry,stretch,cutTile]

theorem top_count : (H.bigTop d M xs q N).k = H.residualArity d M xs q N := by
  rw [Branch.k,top_children,List.length_map,withSingles,List.length_append,List.length_map,
    Rat.natCast_add]
  rfl

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

include hb
theorem first_left (xs : List (Link I)) : q.firstKid ∈ H.omitted d M xs q N := by
  have hl := (h.coarse.member _ hq).2.1
  refine mem_leftover.mpr ⟨hl.first_mem,?_⟩
  intro he
  obtain ⟨D,hd,ha⟩ := List.mem_flatten.mp he
  obtain ⟨W,hw,hD⟩ := List.mem_flatMap.mp hd
  exact (h.strand_spec hm hq hn hb hw).original_free h hm hl hD ha rfl

theorem bigTop_legal (xs : List (Link I)) : (H.bigTop d M xs q N).Legal := by
  have hl := (h.coarse.member _ hq).2.1
  have hp := h.block_pieces hm hq hn hb xs
  constructor
  · rw [top_children]
    exact hl.grouping (hp.singles hl.unique)
  · rw [top_children,List.length_map]
    exact hp.still_many hl.unique hl.many (h.first_left hm hq hn hb xs)

end Placed
end ConstrainedForest.Instance.TrailSystem

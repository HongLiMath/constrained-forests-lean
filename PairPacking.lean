import ShapeCount
/-! Pair packing, support and lifting for a merger of the actual market. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Kruskal Strata BSet Bundle
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (N : Decomposer (ChildPair I.n)) (a : Rat)
def pairKey := (ends M).shape q.classes
def pairList := Bundle.keys (pairKey M q) (H.localList d M q)
def pairWeight := Bundle.weight (pairKey M q) (H.localList d M q) (Link.rate H)
def pairLaw := (pairEnds I.n).distribution q.classes (H.pairList d M q)
  (fun b => liftRate a * H.pairWeight d M q b) N
def expandPairs := Bundle.restore (.access M.root) (pairKey M q) (H.localList d M q) (Link.rate H)
def expanded := H.expandPairs d M q (H.pairLaw d M q N a)
variable {H d M N q a} {y : I.Point}

theorem local_projection (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (hl : q.Legal) :
    (ends M).Projection (pairEnds I.n) (pairKey M q) q.top q.classes (H.localList d M q) :=
  Ends.shape_projection (H.local_support d M hl) hl

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem local_rate_nn (q : Branch I.n) : Nonnegative (H.localList d M q) (Link.rate H) :=
  fun _ he => rate_nn h hm (List.mem_filter.mp he).1

variable (hl : q.Legal) (hs : sub q.top H.P) (hn : ConvexRecovery N)
    (ha : 0 ≤ a) (hb : a < 1) (hz : Strata.excess (H.market d M) q.top ≤ a)
include hl hs hn ha hb hz
theorem pair_pack :
    (pairEnds I.n).Packed q.top q.classes (H.pairList d M q)
      (fun b => liftRate a * H.pairWeight d M q b) (H.pairLaw d M q N a) :=
  (H.local_projection d M hl).packed hn hl.nonempty (h.local_rate_nn hm q)
    (Rat.le_of_lt (lift_value ha hb).2.1) (h.scaled_cover hm hl hs ha hb hz)

theorem pair_count :
    (H.pairLaw d M q N a).length ≤ q.kids.length*q.kids.length :=
  Ends.pair_support_size (H.local_support d M hl) hl
    (fun _ he => (end_info M hl (List.mem_filter.mp he).2).2.2.2.2)
    (h.pair_pack hm hl hs hn ha hb hz)

theorem expanded_pack :
    let m := H.expanded d M q N a
    let xs := H.localList d M q
    m.Valid ∧ m.Supports ((ends M).candidate q.top q.classes xs) ∧
    Capacity xs (H.scaledRate a) m ∧ m.length ≤ q.kids.length*q.kids.length*(xs.length+1) := by
  obtain ⟨h1,h2,h3,h4⟩ := (H.local_projection d M hl).lift_packing
    (h.pair_pack hm hl hs hn ha hb hz) (h.local_rate_nn hm q) (.access M.root)
  exact ⟨h1,h2,h3,Nat.le_trans h4 (Nat.mul_le_mul_right _ (h.pair_count hm hl hs hn ha hb hz))⟩
end Placed
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Placed.expanded_pack

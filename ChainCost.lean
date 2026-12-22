import RemainingRuns
/-! Bound the sum of the lost positions and the number of surviving
chains by the two quantities already charged to the trial. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def chainWaste := H.lostSlots d M xs q N + H.strandCount d M xs q N
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

theorem chain_waste_arith {n a l u g i r : Rat}
    (h1 : n ≤ 3*i+l+r) (h2 : i ≤ 10*l+u)
    (h3 : l ≤ 3*g+u) (h4 : r ≤ 4*g) (h5 : a ≤ 2*n+l)
    (hg : 0 ≤ g) (hu : 0 ≤ u) :
    n+a ≤ 300*g+110*u := by grind
theorem lost_eq (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I) :
    missing (H.positions d M xs q N)
      (surviving (H.positions d M xs q N) (H.slotTree d M xs q N)
        (H.soundSlot d M xs q N) (H.runs d M xs q N).flatten) =
      H.lostSlots d M xs q N := by
  unfold lostSlots chainSlots midway surviving
  apply congrArg (missing (H.positions d M xs q N))
  apply congrArg (fun f => (H.positions d M xs q N).filter f)
  funext P
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_iff]

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

include hb in
theorem waste_bound (xs : List (Link I)) :
    H.chainWaste d M xs q N ≤
      300*H.gainCount d M xs q N+110*H.unmatched d M xs q N := by
  have ht := survives_bound (h.local_max hm hq hn xs).tree (h.positions_many hm hq hn xs)
    (H.soundSlot d M xs q N) (H.runs d M xs q N).flatten
  rw [lost_eq,runs_length] at ht
  have hr : ((H.runs d M xs q N).length:Rat) ≤ H.gainCount d M xs q N :=
    Rat.natCast_le_natCast.mpr (release_sizes hb xs M N).2
  have h0 : 0 ≤ H.unmatched d M xs q N := by
    rw [← h.solitary_count hm hq hn xs]; exact Rat.natCast_nonneg
  exact chain_waste_arith (n:=H.lostSlots d M xs q N) (a:=H.strandCount d M xs q N)
    (g:=H.gainCount d M xs q N) (u:=H.unmatched d M xs q N)
    (l:=(H.leafNumber d M xs q N:Rat)) ht
    (h.irregular_slots hm hq hn xs) (h.gain_leaves hm hq hn hb xs)
    (Rat.mul_le_mul_of_nonneg_left hr (by decide +kernel))
    (h.strands_bound hm hq hn xs) (H.gain_nonneg d M xs q N) h0

omit hq in
theorem waste_sum :
    H.largeSum d (fun q => H.chainWaste d M (H.largeLinks d M N) q N) ≤
      300*H.releasedValue d M N +
        110*H.largeSum d (fun q => H.unmatched d M (H.largeLinks d M N) q N) := by
  have ht := h.toPriced.large_mono (f:=fun q => H.chainWaste d M (H.largeLinks d M N) q N)
    (g:=fun q => 300*H.gainCount d M (H.largeLinks d M N) q N +
      110*H.unmatched d M (H.largeLinks d M N) q N)
    (fun _ hq hb => h.waste_bound hm hq hn hb _)
  rw [largeSum_add,largeSum_mul,largeSum_mul] at ht
  exact ht
end Placed
end ConstrainedForest.Instance.TrailSystem

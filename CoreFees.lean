import CoreNet
/-! Price bounds for the full and the restricted core networks. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point}

def visitor (j : Key I) (a : Fragment I) :=
  if a.side = some j then a.seg.len else 0

theorem visitors_eq (hg : H.green d j p = false) :
    span (H.guestsAt d j p) =
      rs (H.tiles d p) (fun q => rs (H.pieces d p q) (visitor j)) := by
  rw [guestsAt,hg,if_neg (by decide),span,rs_map,rs_filter,← rs_flat,← fragments]
  apply rs_congr
  intro a _
  by_cases he : a.side = some j <;> simp [visitor,he]

namespace Placed
variable (h : H.Placed d y)
include h
theorem guest_bound (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hg : H.green d j p = false) :
    rs (H.pieces d p q) (visitor j) ≤ H.foreignPiece d j p q := by
  unfold foreignPiece
  split
  · rw [← h.pieces_sum hp hq]
    apply rs_mono
    intro a ha
    unfold visitor; split
    · exact Rat.le_refl
    · exact (h.piece_spec hp hq ha).interval.nn
  next he =>
    have hz : ∀ a ∈ H.pieces d p q, visitor j a = 0 := by
      intro a ha
      rw [visitor,if_neg]
      intro hs
      obtain ⟨hj,hc⟩ := (h.piece_spec hp hq ha).inner _ hs
      have ht := (retained_iff.mp hj).2
      rw [green,ht,Bool.true_and] at hg
      exact he (by simp [ht,hg,hc])
    rw [rs_eq_zero hz]; exact Rat.le_refl

theorem guest_cost (j : Key I) : span (H.guests d j) ≤ H.foreignInside d j := by
  rw [guests,span_flat,foreignInside]
  apply rs_mono
  intro p hp
  cases hg : H.green d j p with
  | false =>
    rw [visitors_eq hg]
    exact rs_mono (fun _ hq => h.guest_bound hp hq hg)
  | true =>
    rw [guestsAt,if_pos hg,span_nil]
    apply rs_nonneg
    intro q hq
    unfold foreignPiece; split
    · exact h.tile_len hp hq
    · exact Rat.le_refl

theorem out_cost (hj : j ∈ H.groups d) : H.outCost d j ≤ H.outsideFund d j := by
  rw [outCost,networkCost,otherEdges,span_append,outsideFund]
  exact Rat.mul_le_mul_of_nonneg_left (price_add (h.guest_cost j) (h.hooks_budget hj false))
    (Rat.le_of_lt I.copy_pos)
theorem out_nn (hj : j ∈ H.groups d) : 0 ≤ H.outCost d j :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg (fun _ he => (h.other_fair hj he).nn))
theorem out_total (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    rs (H.groups d) (H.outCost d) ≤ wasteFactor*H.massCost := by
  apply Rat.le_trans _ (h.core_waste hb)
  rw [waste,← Rat.zero_add (rs _ _)]
  exact price_add omitted_nn (rs_mono (fun _ hj => h.out_cost hj))

theorem core_price (j : Key I) :
    networkCost I (H.coreNetwork d j) = H.inCost d j + H.outCost d j := by
  rw [← h.belonging_cost j,coreNetwork,networkCost,span_append,Rat.mul_add]; rfl
end Placed

theorem cheap_price (j : Key I) : networkCost I (H.cheapNetwork d j) = 2*H.outCost d j := by
  rw [networkCost,cheapNetwork,span_append,span_inflate,span_inflate,Rat.zero_mul,Rat.zero_add,
    ← Rat.mul_assoc,Rat.mul_comm I.copySize,Rat.mul_assoc]; rfl
end ConstrainedForest.Instance.TrailSystem

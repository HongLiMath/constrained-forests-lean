import FreePiece
/-! Deterministically choose the largest color class and detach one
free piece per selected leaf. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def matchedLeaves := (H.positions d M xs q N).filter
  (fun P => leaf (H.slotTree d M xs q N) P && decide (P.length = 2))
def pointing := arrow (H.positions d M xs q N) (H.availableGraph d M q) (peel I)
def selectedLeaves := Pointing.thirdSet (H.pointing d M xs q N) (H.matchedLeaves d M xs q N)
def leafPieces := (H.selectedLeaves d M xs q N).map (peel I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
theorem matched_leaf_iff : P ∈ H.matchedLeaves d M xs q N ↔
    P ∈ H.positions d M xs q N ∧ leaf (H.slotTree d M xs q N) P = true ∧ P.length = 2 := by
  simp [matchedLeaves]

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn
theorem leaf_selection (xs : List (Link I)) :
    Subfamily (H.matchedLeaves d M xs q N) (H.selectedLeaves d M xs q N) ∧
    Pointing.Independent (H.pointing d M xs q N) (H.selectedLeaves d M xs q N) ∧
    (H.matchedLeaves d M xs q N).length ≤ 3*(H.selectedLeaves d M xs q N).length :=
  Pointing.thirdSet_spec _ ((h.position_family hm hq hn xs).unique.sublist List.filter_sublist)

include hb in
theorem leaf_plan (xs : List (Link I)) :
    H.ReleasePlan d M xs q (H.leafPieces d M xs q N) := by
  obtain ⟨hs,hi,_⟩ := h.leaf_selection hm hq hn xs
  have ht := h.position_family hm hq hn xs
  have hp := fun P (hp : P ∈ H.selectedLeaves d M xs q N) =>
    matched_leaf_iff.mp (hs.incl _ hp)
  have hr := (Subfamily.filtered ht.unique
    (fun P => leaf (H.slotTree d M xs q N) P && decide (P.length=2))).trans hs
  have hf := fun P (he : P ∈ H.selectedLeaves d M xs q N) =>
    h.peel_spec hm hq hn hb (hp P he).1 (hp P he).2.2
  apply free_plan (ht.pieces.limit hr) hf
  apply remainder_joins ht (fun _ he => h.slot_connected hm hq hn hb he)
    (h.local_max hm hq hn xs).toWithin hr.incl (fun _ he => (hp _ he).2.1)
    (fun _ he => (hf _ he).inside) _ hi
  intro P he
  obtain ⟨hP,_,h2⟩ := hp P he
  obtain ⟨a,b,rfl⟩ := length_pair h2
  exact h.has_outlet hm hq hn hb hP
end Placed
end ConstrainedForest.Instance.TrailSystem

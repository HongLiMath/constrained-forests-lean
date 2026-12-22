import SlotBoundary
/-! Collect the path properties used by the interface argument.
Every cheap edge between different slots uses a tree adjacency. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
abbrev Strand (I : Instance) := List (Position I)
structure Line (W : Strand I) : Prop where
  within : Subfamily (H.chainSlots d M xs q N) W
  follows : FG.follows (H.slotTree d M xs q N) W = true
  pieces : Pieces q.kids W
  unmarked : InSet (H.unmarked d M xs q) W.flatten
  complete : ∀ P ∈ W, ∀ Q ∈ H.positions d M xs q N, P ≠ Q →
    ∀ a ∈ P, ∀ b ∈ Q, Adj (H.cheapGraph d M q) a b → Adj (H.slotTree d M xs q N) P Q
  tree : FG.Tree (H.positions d M xs q N) (H.slotTree d M xs q N)
  grouping : Grouping q.kids (H.positions d M xs q N)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

variable {W : Strand I}
namespace Line
variable (w : H.Line d M xs q N W)
include w
theorem slot (hp : P ∈ W) : P ∈ H.positions d M xs q N :=
  (chain_slot.mp (w.within.incl _ hp)).1
theorem regular (hp : P ∈ W) : H.soundSlot d M xs q N P = true :=
  chain_regular (w.within.incl _ hp)
theorem pair (hp : P ∈ W) : P.length = 2 := (sound_iff.mp (w.regular hp)).2.2
theorem degree_two (hp : P ∈ W) : FG.degree (H.slotTree d M xs q N) P = 2 :=
  (sound_iff.mp (w.regular hp)).1
theorem flat : Subfamily q.kids W.flatten := w.pieces.flat
end Line
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

include hb in
theorem strand_spec (hw : W ∈ H.strands d M xs q N) : H.Line d M xs q N W := by
  have hc := h.strand_cover hm hq hn xs
  have hp := hc.within _ hw
  have ht := h.position_family hm hq hn xs
  have hu : Subfamily (H.positions d M xs q N) W :=
    (Subfamily.filtered ht.unique _).trans hp
  refine ⟨hp,hc.follows_edges _ hw,ht.pieces.limit hu,?_,?_,(h.local_max hm hq hn xs).tree,ht⟩
  · intro a ha
    obtain ⟨P,hP,hv⟩ := List.mem_flatten.mp ha
    obtain ⟨x,z,rfl⟩ := length_pair (sound_iff.mp (chain_regular (hp.incl _ hP))).2.2
    obtain ⟨_,hx,hz,_⟩ := h.pair_shape hm hq hn (hu.incl _ hP)
    rcases (show a=x ∨ a=z by simpa using hv) with rfl|rfl
    · exact hx
    · exact hz
  · intro P hP Q hQ hd a ha b hbc he
    apply (sound_iff.mp (chain_regular (hp.incl _ hP))).2.1 Q hQ hd
    exact contract_adj.mpr ⟨hu.incl _ hP,hQ,hd,FG.touches_iff.mpr
      ⟨a,ha,b,hbc,allow_edge hb he⟩⟩
end Placed
end ConstrainedForest.Instance.TrailSystem

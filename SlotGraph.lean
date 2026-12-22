import ChildConnectivity
/-! The contracted graph of allowed links admits a computable tree that
is locally maximal for the number of leaves. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def availableGraph := kidGraph q.kids (H.allowed d M q)
def skeleton := FG.contract (H.positions d M xs q N) (H.availableGraph d M q)
def slotTree := leafTree (H.positions d M xs q N) (H.skeleton d M xs q N)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn
theorem fixed_slot (xs : List (Link I)) :
    [q.firstKid] ∈ H.positions d M xs q N :=
  Matching.cell_iff.mpr (.inr ⟨q.firstKid,h.fixed_child hm hq hn xs,rfl⟩)

theorem local_max (xs : List (Link I)) :
    Maximal (H.positions d M xs q N) (H.skeleton d M xs q N) (H.slotTree d M xs q N) := by
  have hg := h.position_family hm hq hn xs
  have ht := contract_joins hg (h.toPriced.allowed_joins hq M)
  exact leafTree_spec hg.unique (List.ne_nil_of_mem (h.fixed_slot hm hq hn xs))
    (contract_supported _ _) ht.connected

theorem slot_shape (hp : P ∈ H.positions d M xs q N) :
    (∃ A ∈ H.solitary d M xs q N, [A]=P) ∨
    ∃ a b : I.Cut, P = [a,b] ∧ a ≠ b ∧ a ∈ H.unmarked d M xs q ∧
      b ∈ H.unmarked d M xs q ∧ Adj (kidGraph q.kids (H.cheapLocal d M q)) a b := by
  rcases Matching.cell_iff.mp hp with ⟨i,hi,rfl⟩|he
  · right
    obtain ⟨a,b,he,hd⟩ := (h.matching_on hm hq hn xs).pair hi
    have ha : a ∈ Matching.endsOf q.kids edgeHit i := by rw [he]; simp
    have hc : b ∈ Matching.endsOf q.kids edgeHit i := by rw [he]; simp
    obtain ⟨ha',hu⟩ := Matching.mem_ends.mp ha
    obtain ⟨hc',hv⟩ := Matching.mem_ends.mp hc
    exact ⟨a,b,he,hd,h.paired_free hm hq hn hi ha,h.paired_free hm hq hn hi hc,
      kid_adj.mpr ⟨ha',hc',hd,i,h.paired_cheap hm hq hn hi,hu,hv⟩⟩
  · exact .inl he

theorem pair_shape (hp : [A,C] ∈ H.positions d M xs q N) :
    A ≠ C ∧ A ∈ H.unmarked d M xs q ∧ C ∈ H.unmarked d M xs q ∧
    Adj (kidGraph q.kids (H.cheapLocal d M q)) A C := by
  rcases h.slot_shape hm hq hn hp with ⟨_,_,he⟩|⟨a,b,he,ht⟩
  · simp at he
  · simp at he
    rw [he.1,he.2]
    exact ht

omit h hm hq hn in
theorem allow_edge (hb : H.large d q = true) (he : Adj (kidGraph q.kids (H.cheapLocal d M q)) A C) :
    Adj (H.availableGraph d M q) A C := by
  obtain ⟨ha,hc,hd,i,hi,hu,hv⟩ := kid_adj.mp he
  exact kid_adj.mpr ⟨ha,hc,hd,i,cheap_allowed hb hi,hu,hv⟩

include hb in
theorem slot_connected (hp : P ∈ H.positions d M xs q N) : Joins P (H.availableGraph d M q) := by
  rcases h.slot_shape hm hq hn hp with ⟨A,_,rfl⟩|⟨a,b,rfl,_,_,_,he⟩
  · exact single_joins _ _
  · exact (allow_edge hb he).joins
end Placed
end ConstrainedForest.Instance.TrailSystem

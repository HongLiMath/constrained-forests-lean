import ReleasePlan
/-! Cheap pairs supply legal detachable pieces, whether they were
selected by the original matching or by a later local replacement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
structure FreePiece (P U : Position I) : Prop where
  inside : Subfamily P U
  nonempty : ∃ a, a ∈ U
  free : InSet (H.unmarked d M xs q) U
  zero : I.f (unite U) = false
  joins : Joins U (H.availableGraph d M q)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
theorem free_plan {R : List (Position I)} {f : Position I → Position I}
    (hr : Pieces q.kids R)
    (hf : ∀ P ∈ R, H.FreePiece d M xs q P (f P))
    (hc : Joins (leftover q.kids (R.map f)) (H.availableGraph d M q)) :
    H.ReleasePlan d M xs q (R.map f) := by
  refine ⟨hr.shrink f (fun _ hp => (hf _ hp).inside) (fun _ hp => (hf _ hp).nonempty),
    ?_,?_,?_,hc⟩
  · intro U hu
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hu
    exact (hf P hp).free
  · intro U hu
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hu
    exact (hf P hp).zero
  · intro U hu
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hu
    exact (hf P hp).joins

theorem Priced.cheap_piece (h : H.Priced d) (hq : q ∈ H.book d) (hb : H.large d q = true)
    (ha : A ∈ H.unmarked d M xs q) (hc : C ∈ H.unmarked d M xs q)
    (he : Adj (kidGraph q.kids (H.cheapLocal d M q)) A C) :
    H.FreePiece d M xs q [A,C] (release I A C) := by
  have hj := release_connected (Placed.allow_edge hb he)
  obtain ⟨ha',hc',hd,i,hi,hu,hv⟩ := kid_adj.mp he
  obtain ⟨hs,hn⟩ := release_sub (I:=I) hd
  refine ⟨hs,hn,?_,h.cheap_zero hq hb ha' hc' hd hi hu hv,hj⟩
  intro a hh
  have ht := hs.incl _ hh
  simp at ht
  rcases ht with rfl|rfl
  · exact ha
  · exact hc

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn
include hb
theorem peel_spec (hp : P ∈ H.positions d M xs q N) (hm' : P.length=2) :
    H.FreePiece d M xs q P (peel I P) := by
  obtain ⟨a,b,rfl⟩ := length_pair hm'
  obtain ⟨_,ha,hc,he⟩ := h.pair_shape hm hq hn hp
  exact h.toPriced.cheap_piece hq hb ha hc he
end Placed
end ConstrainedForest.Instance.TrailSystem

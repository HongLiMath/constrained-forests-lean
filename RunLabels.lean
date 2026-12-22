import ChainRuns
/-! Recover the original slots and marks of the positions on a run. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem Pieces.enlarge {α : Type} {V W : List α} {Z : List (List α)}
    (h : Pieces V Z) (he : Subfamily W V) : Pieces W Z :=
  ⟨h.unique,h.nonempty,fun _ ha => he.trans (h.within _ ha),h.separate⟩
end ConstrainedForest

namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {R : List (Position I)}
theorem FreePiece.enlarge (hf : H.FreePiece d M xs q P Q) {L : Position I}
    (he : InSet L P) : H.FreePiece d M xs q L Q :=
  ⟨⟨hf.inside.unique,fun _ ha => he _ (hf.inside.incl _ ha)⟩,hf.nonempty,hf.free,hf.zero,hf.joins⟩

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn
theorem run_family (xs : List (Link I)) :
    Pieces (H.positions d M xs q N) (H.runs d M xs q N) :=
  (H.run_pack d M xs q N).toPieces.enlarge
    (Subfamily.filtered (h.position_family hm hq hn xs).unique _)

theorem run_parts (hr : R ∈ H.runs d M xs q N) : Pieces q.kids R :=
  (h.position_family hm hq hn xs).pieces.limit ((h.run_family hm hq hn xs).within _ hr)

theorem run_unmarked (hp : P ∈ H.runSlots d M xs q N) : InSet (H.unmarked d M xs q) P := by
  obtain ⟨a,b,rfl⟩ := length_pair (run_regular hp).2
  obtain ⟨_,ha,hb',_⟩ := h.pair_shape hm hq hn (run_slot.mp hp).1
  intro x hx
  rcases (show x=a ∨ x=b by simpa using hx) with rfl|rfl
  · exact ha
  · exact hb'

include hb in
theorem slot_clique (hp : P ∈ H.positions d M xs q N) : Clique (H.availableGraph d M q) P := by
  rcases h.slot_shape hm hq hn hp with ⟨_,_,rfl⟩|⟨a,b,rfl,_,_,_,he⟩
  · exact single_clique _ _
  · exact (allow_edge hb he).clique

omit h hm hq hn in
theorem outside_run (hb : H.large d q = true)
    (hp : P ∈ H.runSlots d M xs q N) (hq' : Q ∈ H.runSlots d M xs q N)
    (he : Adj (H.slotTree d M xs q N) P Q) (ha : A ∈ P) :
    ∃ x ∈ Q, Adj (H.availableGraph d M q) A x := by
  obtain ⟨x,hx,hh⟩ := reaches_iff.mp (run_reaches hp hq' he) A ha
  exact ⟨x,hx,allow_edge hb hh⟩
end Placed
end ConstrainedForest.Instance.TrailSystem

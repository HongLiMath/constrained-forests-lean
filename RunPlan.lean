import RunSplice
/-! Simultaneous run releases and the deterministic choice between
the two local candidates. At small mergers take the empty release plan. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def bestPieces := Pointing.longer (H.leafPieces d M xs q N) (H.runPieces d M xs q N)
def releases := if H.large d q then H.bestPieces d M xs q N else []
def gainCount : Rat := (H.releases d M xs q N).length
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

theorem gain_nonneg (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I) :
    0 ≤ H.gainCount d M xs q N := Rat.natCast_nonneg

theorem release_sizes (hb : H.large d q = true) (xs : List (Link I)) (M : Engine I)
    (N : PairSolver I) :
    (H.leafPieces d M xs q N).length ≤ (H.releases d M xs q N).length ∧
    (H.runs d M xs q N).length ≤ (H.releases d M xs q N).length := by
  rw [releases,if_pos hb,bestPieces]
  have ht := Pointing.prefer (H.leafPieces d M xs q N) (H.runPieces d M xs q N)
  exact ⟨ht.1,by simpa only [runPieces,List.length_map] using ht.2⟩
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

include hb in
theorem run_plan (xs : List (Link I)) :
    H.ReleasePlan d M xs q (H.runPieces d M xs q N) := by
  have hp := h.position_family hm hq hn xs
  have hs := h.run_family hm hq hn xs
  have ht := fun R (hr : R ∈ H.runs d M xs q N) => h.splice_spec hm hq hn hb hr
  have hg : ∀ P ∈ (H.runs d M xs q N).map List.flatten,
      H.FreePiece d M xs q P (H.splice d M q P) := by
    intro P he
    obtain ⟨R,hr,rfl⟩ := List.mem_map.mp he
    exact (ht R hr).1
  apply free_plan (hp.pieces.nested hs) hg
  exact after_joins hp hs (fun _ hr => (ht _ hr).1.inside) (fun _ hr => (ht _ hr).2)
    (h.local_max hm hq hn xs).toWithin (fun _ ha => h.slot_clique hm hq hn hb ha)

theorem release_plan (xs : List (Link I)) :
    H.ReleasePlan d M xs q (H.releases d M xs q N) := by
  rw [releases]
  split
  next hl =>
    rw [bestPieces,Pointing.longer]
    split
    · exact h.leaf_plan hm hq hn hl xs
    · exact h.run_plan hm hq hn hl xs
  next => exact h.toPriced.no_release hq M xs

include hb in
theorem gain_leaves (xs : List (Link I)) :
    (H.leafNumber d M xs q N:Rat) ≤
      3*H.gainCount d M xs q N + H.unmatched d M xs q N := by
  rw [gainCount,← h.solitary_count hm hq hn xs]
  have he := h.leaf_yield hm hq hn xs
  have ht := (release_sizes hb xs M N).1
  exact_mod_cast (show H.leafNumber d M xs q N ≤ 3*(H.releases d M xs q N).length +
    (H.solitary d M xs q N).length by omega)
end Placed
end ConstrainedForest.Instance.TrailSystem

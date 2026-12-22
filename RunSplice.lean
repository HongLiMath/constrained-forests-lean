import RunLabels
/-! For the two middle slots of an actual eligible run, certify its
chosen release and a surviving path between the outer slots. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {R : List (Position I)}
theorem splice_eval (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
    (a b c z : I.Cut) (hp : P.length=2) (hq : Q.length=2) :
    H.splice d M q [P,[a,b],[c,z],Q].flatten =
      release I a (picked (H.cheapGraph d M q) a b c z) := by
  obtain ⟨x,y,rfl⟩ := length_pair hp
  obtain ⟨u,v,rfl⟩ := length_pair hq
  rfl

theorem pair_inside_run {a b c z w : I.Cut} (hw : w ∈ [c,z]) :
    InSet [P,[a,b],[c,z],Q].flatten [a,w] := by
  intro x hx
  rcases (show x=a ∨ x=w by simpa using hx) with rfl|rfl
  · exact List.mem_flatten.mpr ⟨[x,b],by simp,by simp⟩
  · exact List.mem_flatten.mpr ⟨[c,z],by simp,hw⟩
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn
include hb
theorem splice_spec (hr : R ∈ H.runs d M xs q N) :
    H.FreePiece d M xs q R.flatten (H.splice d M q R.flatten) ∧
    Protects (H.availableGraph d M q) (H.slotTree d M xs q N) R (H.splice d M q R.flatten) := by
  obtain ⟨h4,hs,ht⟩ := on_run hr
  obtain ⟨P,B,C',Q,rfl⟩ := length_four h4
  have hp := hs.incl P (by simp)
  have hB := hs.incl B (by simp)
  have hC := hs.incl C' (by simp)
  have hQ := hs.incl Q (by simp)
  obtain ⟨h1,h2,h3⟩ := follows_four.mp ht
  obtain ⟨a,b,rfl⟩ := length_pair (run_regular hB).2
  obtain ⟨c,z,rfl⟩ := length_pair (run_regular hC).2
  let L := H.cheapGraph d M q
  let i := picked L a b c z
  let j := spared L a b c z
  have hi : i ∈ [c,z] := picked_mem L a b c z
  have hj : j ∈ [c,z] := spared_mem L a b c z
  obtain ⟨hi',hj'⟩ := matching_two (run_reaches hB hC h2) (run_reaches hC hB h2.symm)
  have ha := h.run_unmarked hm hq hn hB a (by simp)
  have hw := h.run_unmarked hm hq hn hC i hi
  have hf := h.toPriced.cheap_piece hq hb ha hw hi'
  rw [H.splice_eval d M q a b c z (run_regular hp).2 (run_regular hQ).2]
  refine ⟨hf.enlarge (pair_inside_run hi),?_⟩
  have hab := (h.pair_shape hm hq hn (run_slot.mp hB).1).1
  have hcz := (h.pair_shape hm hq hn (run_slot.mp hC).1).1
  exact run_safe (h.run_parts hm hq hn hr)
    (a:=a) (b:=b) (by simp) (by simp) hi hj hab (pick_ne hcz) hf.inside.incl
    (run_regular hB).1 (run_regular hC).1 h1 h2 h3
    (outside_run hb hB hp h1.symm (by simp)) (outside_run hb hC hQ h3 hj)
    (allow_edge hb hj')
end Placed
end ConstrainedForest.Instance.TrailSystem

import PTPrior
import PTAfterPairs
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Uniform bounds on one local list. Each Kruskal scan takes at most n edges. A release plan uses a filtered color class or a packing of four-vertex paths. -/
open Instance.TrailSystem Kruskal Off BSet Strata FG

theorem grow_list {n : Nat} {α : Type} (E : Ends n α) (s : List α) (w : α → Rat)
    (k : Nat) (B : Group n) :
    (E.grow s w k B).length ≤ k ∧ InSet s (E.grow s w k B) := by
  induction k generalizing B with
  | zero => simp [Ends.grow,InSet]
  | succ k ih =>
    rw [Ends.grow]
    cases he : E.pick s w B with
    | none => simp [InSet]
    | some e =>
      have ht := ih (E.merge B e).cache
      refine ⟨Nat.succ_le_succ ht.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (List.mem_filter.mp (argmin_spec he).1).1
      exact ht.2 _ hx

theorem packed_size {α : Type} [DecidableEq α] (V : List α) (T : FG.Graph α) :
    (packing4 V T).length ≤ V.length^4 := by
  have hh := four_packed V T
  apply Nat.le_trans (length_included hh.unique hh.selected)
  apply Nat.le_trans (List.length_filter_le ..)
  suffices ∀ k, (wordsOf V k).length ≤ V.length^k from this 4
  intro k
  induction k with
  | zero => simp [wordsOf]
  | succ k ih =>
    rw [wordsOf,Nat.pow_succ,Nat.mul_comm]
    exact length_flat_bound fun _ _ => by rw [List.length_map]; exact ih

variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : PairSolver I) (xs : List (Link I)) (q : Branch I.n)

def slotCap := (H.cheapLocal d M q).length + q.kids.length
def linkCap := (slotCap H d M q + (slotCap H d M q)^4 + 1)*I.n
pt_derive slotCap
pt_derive linkCap

theorem slot_count : (H.positions d M xs q N).length ≤ slotCap H d M q := by
  simp only [positions,Matching.cells,List.length_append,List.length_map,slotCap]
  exact Nat.add_le_add (List.length_take_le ..) (List.length_filter_le ..)

theorem release_count :
    (H.releases d M xs q N).length ≤ slotCap H d M q + (slotCap H d M q)^4 := by
  have h := slot_count H d M N xs q
  have ha : (H.leafPieces d M xs q N).length ≤ slotCap H d M q := by
    rw [leafPieces,List.length_map,selectedLeaves,Pointing.thirdSet]
    obtain ⟨i,he⟩ := Pointing.largest_shade (H.matchedLeaves d M xs q N)
      (Pointing.paint (H.pointing d M xs q N) (H.matchedLeaves d M xs q N).length
        (H.matchedLeaves d M xs q N))
    rw [he]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..) h)
  have hb : (H.runPieces d M xs q N).length ≤ (slotCap H d M q)^4 := by
    rw [runPieces,List.length_map,List.length_map,runs]
    exact Nat.le_trans (packed_size _ _) (Nat.pow_le_pow_left
      (Nat.le_trans (List.length_filter_le ..) h) _)
  unfold releases bestPieces Pointing.longer
  split
  · split <;> omega
  exact Nat.zero_le _

theorem selection_size :
    (H.selectAt d M N xs q).length ≤ linkCap H d M q ∧
    InSet (H.allowed d M q) (H.selectAt d M N xs q) := by
  have ha : ∀ P, (H.partTree d M q P).length ≤ I.n ∧
      InSet (H.partLinks d M q P) (H.partTree d M q P) :=
    fun P => grow_list (ends M) _ _ I.n (q.restrictTo P).classes
  unfold selectAt largeChoice spliceForest
  constructor
  · apply Nat.le_trans (length_flat_bound (c:=I.n) (fun P _ => (ha P).1))
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (release_count H d M N xs q))
  intro a hx
  obtain ⟨P,_,he⟩ := List.mem_flatMap.mp hx
  exact (List.mem_filter.mp ((ha P).2 a he)).1
end ConstrainedForest.PT

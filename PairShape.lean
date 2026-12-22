import TreeProjection
/-! Simple unordered child pairs use canonical representatives,
while the crossing tests still use arbitrary coarser partitions. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Strata Kruskal BSet Bundle
variable {n : Nat} {q : Branch n} {P : Mask n} {B D : Group n}
    {x y : Fin n} {α : Type} {xs : List α}

abbrev ChildPair (n : Nat) := Fin n × Fin n
def pairEnds (n : Nat) : Ends n (ChildPair n) := ⟨Prod.fst,Prod.snd⟩
def orderedPair (x y : Fin n) : ChildPair n := if x ≤ y then (x,y) else (y,x)
theorem order_symm (x y : Fin n) : orderedPair x y = orderedPair y x := by
  unfold orderedPair
  split <;> split <;> grind
theorem Blocks.reverse_cell (D : Group n) (x y : Fin n) : D.cell y x = D.cell x y :=
  Bool.eq_iff_iff.mpr ⟨D.symm,D.symm⟩
theorem Blocks.rep_cell (h : B.refines D) (x y : Fin n) :
    D.cell (B.rep x) (B.rep y) = D.cell x y := by
  rw [← D.congr _ _ (h _ _ (B.rep_mem x)),D.reverse_cell (B.rep y) x,
    ← D.congr _ _ (h _ _ (B.rep_mem y)),D.reverse_cell x y]

theorem Strata.Branch.Legal.inside_rep (hl : q.Legal) (hx : q.top x = true) :
    q.top (q.classes.rep x) = true := by
  obtain ⟨A,ha,he⟩ := hl.covers _ hx
  have hr := q.classes.rep_mem x
  rw [q.classes_eq] at hr ⊢
  exact hl.below _ ha _ (((signature_iff _ _ _).mp hr A ha).symm.trans he)

namespace Ends
variable (E : Ends n α) (B : Group n)
def shape (e : α) := orderedPair (B.rep (E.left e)) (B.rep (E.right e))
variable {E B}

theorem crossing_shape (h : B.refines D) (e : α) :
    (pairEnds n).openEdge D (E.shape B e) = E.openEdge D e := by
  unfold openEdge shape orderedPair pairEnds
  split
  · exact congrArg (!·) (Blocks.rep_cell h _ _)
  · exact congrArg (!·) ((Blocks.rep_cell h _ _).trans (D.reverse_cell _ _))

theorem shape_projection (h : E.supported q.top xs) (hl : q.Legal) :
    E.Projection (pairEnds n) (E.shape q.classes) q.top q.classes xs := by
  refine ⟨h,?_,fun _ hd _ _ => crossing_shape hd _⟩
  intro e he
  obtain ⟨hx,hy⟩ := h e he
  unfold shape orderedPair
  split
  · exact ⟨hl.inside_rep hx,hl.inside_rep hy⟩
  · exact ⟨hl.inside_rep hy,hl.inside_rep hx⟩

theorem shape_fresh {e : α} (he : E.openEdge B e = true) :
    (E.shape B e).1 ≠ (E.shape B e).2 := by
  have h : B.rep (E.left e) ≠ B.rep (E.right e) := by
    intro hh
    simp [openEdge,B.rep_eq.mp hh] at he
  unfold shape orderedPair
  split
  · exact h
  · exact Ne.symm h

theorem shape_range {e : α} (h : E.supported P xs) (he : e ∈ xs) (B : Group n) :
    B.onto P (E.shape B e).1 = true ∧ B.onto P (E.shape B e).2 = true := by
  have hx := (B.onto_iff (X:=P)).mpr ⟨_,(h e he).1,rfl⟩
  have hy := (B.onto_iff (X:=P)).mpr ⟨_,(h e he).2,rfl⟩
  unfold shape orderedPair
  split
  · exact ⟨hx,hy⟩
  · exact ⟨hy,hx⟩
end Ends
end ConstrainedForest

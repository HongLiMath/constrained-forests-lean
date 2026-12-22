import PairShape
/-! An extra unused diagonal coordinate absorbs the +1 in the
general Caratheodory bound on support size. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Strata Kruskal BSet Bundle
variable {n : Nat} {q : Branch n} {P : Mask n} {B : Group n}
    {x y : Fin n} {α : Type} {xs : List α} {E : Ends n α}

def allOrdered (P : Mask n) : List (ChildPair n) :=
  let vs := (List.finRange n).filter P
  vs.flatMap fun a => vs.map fun b => (a,b)

theorem ordered_mem {e : ChildPair n} : e ∈ allOrdered P ↔ P e.1 = true ∧ P e.2 = true := by
  obtain ⟨x,y⟩ := e
  simp [allOrdered,mem_all]

theorem ordered_bound (P : Mask n) : (allOrdered P).length ≤ card P * card P := by
  apply length_flat_bound
  intro _ _
  rw [List.length_map]
  exact Nat.le_refl _

theorem Ends.number_shapes (h : E.supported P xs) (hl : Live P)
    (ho : ∀ i ∈ xs, E.openEdge B i = true) :
    (keys (E.shape B) xs).length + 1 ≤ card (B.onto P) * card (B.onto P) := by
  obtain ⟨x,hx⟩ := hl
  let a := (B.rep x,B.rep x)
  have he : a ∉ keys (E.shape B) xs := by
    intro ha
    obtain ⟨e,hm,hh⟩ := (key_iff _ _).mp ha
    have := shape_fresh (ho e hm)
    rw [hh] at this
    exact this rfl
  have hs : InSet (allOrdered (B.onto P)) (a :: keys (E.shape B) xs) := by
    intro b hb
    rw [ordered_mem]
    rcases List.mem_cons.mp hb with hh | hh
    · rw [hh]
      exact ⟨B.onto_iff.mpr ⟨_,hx,rfl⟩,B.onto_iff.mpr ⟨_,hx,rfl⟩⟩
    · obtain ⟨i,hi,rfl⟩ := (key_iff _ _).mp hh
      exact shape_range h hi B
  exact Nat.le_trans (length_included (List.nodup_cons.mpr ⟨he,distinct _ _⟩) hs)
    (ordered_bound _)

theorem Strata.Branch.Legal.class_count (hl : q.Legal) :
    card (q.classes.onto q.top) = q.kids.length := by
  have he := hl.rank_eq
  rw [Blocks.rank,mass_card,Branch.k] at he
  exact Nat.le_antisymm (Rat.natCast_le_natCast.mp (by rw [he]; exact Rat.le_refl))
    (Rat.natCast_le_natCast.mp (by rw [he]; exact Rat.le_refl))

theorem Ends.pair_support_size {r : ChildPair n → Rat} {m : Law (List (ChildPair n))}
    (h : E.supported q.top xs) (hl : q.Legal)
    (ho : ∀ i ∈ xs, E.openEdge q.classes i = true)
    (hp : (pairEnds n).Packed q.top q.classes (keys (E.shape q.classes) xs) r m) :
    m.length ≤ q.kids.length*q.kids.length := by
  have he := Ends.number_shapes h hl.nonempty ho
  rw [hl.class_count] at he
  exact Nat.le_trans hp.small he
end ConstrainedForest

import BinaryCost
/-! Under a shallower step with the same descendant, the deeper child lies in the shallower child. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


variable {i j : Rise n} {v : Branch n}
namespace Layout
variable (h : Layout tip rule P L)
include h

theorem deeper_child (hq : q ∈ L) (hi : i ∈ ascent L q) (hj : j ∈ ascent L q)
    (hs : sub i.parent.top j.parent.top) : sub i.child j.child := by
  rcases h.ascent_order hq hi hj with he|ha|ha
  · rw [he];exact sub_refl _
  · exact sub_trans (h.step_sub (List.mem_filter.mp hi).1) ha
  · have hm := h.step_sub (List.mem_filter.mp hi).1
    have hl := (h.member _ (ascent_iff.mp hi).1).2.1
    exact False.elim (hl.strict_child (ascent_iff.mp hi).2.1
      (BSet.ext fun _ => ⟨hm _,sub_trans hs ha _⟩))

theorem step_inside (hq : q ∈ L) (hi : i ∈ ascent L q) (hr : r ∈ L)
    (ha : A ∈ r.kids) (hs : sub q.top A) (ht : sub r.top i.parent.top) :
    sub A i.child :=
  h.deeper_child (i:=⟨r,A⟩) hq (ascent_iff.mpr ⟨hr,ha,hs⟩) hi ht

theorem step_top (hi : i ∈ ascent L q) : sub q.top i.parent.top :=
  sub_trans (ascent_iff.mp hi).2.2 (h.step_sub (List.mem_filter.mp hi).1)

theorem desc_card (hq : q ∈ L) (hr : r ∈ L) (hne : q ≠ r) (hs : sub q.top r.top) :
    card q.top < card r.top := by
  obtain ⟨B,hb,ht⟩ := h.descendant hq hr hne hs
  have hl := (h.member _ hr).2.1
  exact Nat.lt_of_le_of_lt (card_sub ht) (hl.smaller hl.many hb)

end Layout
end ConstrainedForest.Strata

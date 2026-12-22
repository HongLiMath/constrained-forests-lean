import TableExit
/-! Every original block strictly between a boundary child and a suppressed source is suppressed. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


namespace Layout
variable (h : Layout tip rule P L)
include h
theorem inside_slot (hq : q ∈ L) (hr : r ∈ L) (hn : q≠r) (hs : sub q.top r.top)
    (ha : A ∈ r.kids) (hx : ∃ x, q.top x=true ∧ A x=true) : sub q.top A := by
  obtain ⟨x,hu,hv⟩ := hx
  obtain ⟨B,hb,hb'⟩ := h.descendant hq hr hn hs
  rw [(h.member _ hr).2.1.separate _ ha _ hb x hv (hb' _ hu)]
  exact hb'

theorem one_lower (ha : IsBlock P L A) (hq : q ∈ L) (hs : sub q.top A)
    (hr : r ∈ L) (ht : sub A r.top) (hn : A ≠ r.top) :
    ∃ B ∈ r.kids, sub A B := by
  obtain ⟨v,hv,rfl⟩ := h.block_head ha hq hs
  exact h.descendant hv hr (fun e => hn (congrArg Branch.top e)) ht

end Layout
end ConstrainedForest.Strata

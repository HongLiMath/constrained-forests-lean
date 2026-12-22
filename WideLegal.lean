import FrontCorrect
/-! Contracting any set of internal nodes preserves legality, including the lower arity bound. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

theorem Branch.Legal.many_after {f : Mask n → List (Mask n)} (h : q.Legal)
    (hf : ∀ A ∈ q.kids, Division A (f A)) : 2 ≤ (q.kids.flatMap f).length := by
  have ha := h.first_mem
  obtain ⟨B,hb,hn⟩ := h.other h.many ha
  obtain ⟨x,hx⟩ := h.live _ ha
  obtain ⟨y,hy⟩ := h.live _ hb
  apply (h.bind hf).arity (h.below _ ha _ hx) (h.below _ hb _ hy)
  intro C hc hx' hy'
  obtain ⟨D,hd,hc'⟩ := List.mem_flatMap.mp hc
  have hs := (hf _ hd).below _ hc'
  exact hn ((h.separate _ hb _ hd y hy (hs y hy')).trans
    (h.separate _ hd _ ha x (hs x hx') hx))

variable {D : Book n} {keep : Mask n → Bool}
namespace History
variable (d : History u P D)
include d

theorem child_front (hq : q ∈ D) (ha : A ∈ q.kids) (keep : Mask n → Bool) :
    Division A (frontier keep D A) ∧
      ∀ j, card A ≤ j → readFront (stages keep D j) A = frontier keep D A := by
  obtain ⟨K,hk,hi⟩ := d.child_tree hq ha
  exact d.front_stable hk hi keep

theorem wide (hq : q ∈ D) (keep : Mask n → Bool) : (widen keep D q).Legal := by
  have hl := (d.member _ hq).2.1
  have hf := fun A ha => (d.child_front hq (A:=A) ha keep).1
  exact ⟨hl.bind hf,hl.many_after hf⟩

theorem front_eq (hq : q ∈ D) (keep : Mask n → Bool) :
    frontier keep D q.top = if keep q.top then [q.top] else (widen keep D q).kids :=
  d.front_round hq keep (fun _ ha => d.child_front hq ha keep) n (card_le_n _)
end History
end ConstrainedForest.Strata

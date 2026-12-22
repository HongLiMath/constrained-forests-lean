import FrontTable
/-! The size cap never binds on valid input. The table stabilizes within n rounds. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
variable {D : Book n} {keep : Mask n → Bool}
namespace History
variable (d : History u P D)
include d

theorem front_round (hq : q ∈ D) (keep : Mask n → Bool)
    (hf : ∀ A ∈ q.kids, Division A (frontier keep D A) ∧
      ∀ j, card A ≤ j → readFront (stages keep D j) A = frontier keep D A)
    (j : Nat) (hj : card q.top ≤ j) :
    readFront (stages keep D j) q.top =
      if keep q.top then [q.top] else q.kids.flatMap (frontier keep D) := by
  have hl := (d.member _ hq).2.1
  cases j with
  | zero =>
    have := hl.smaller hl.many hl.first_mem
    omega
  | succ j =>
    rw [read_step d hq]
    have he : q.kids.flatMap (readFront (stages keep D j)) = q.kids.flatMap (frontier keep D) := by
      apply flat_congr
      intro A ha
      have := hl.smaller hl.many ha
      exact (hf _ ha).2 j (by omega)
    rw [he,List.take_of_length_le (hl.bind (F:=frontier keep D) (fun _ ha => (hf _ ha).1)).bound]

theorem front_stable (h : History u B L) (hi : InSet D L) (keep : Mask n → Bool) :
    Division B (frontier keep D B) ∧
      ∀ j, card B ≤ j → readFront (stages keep D j) B = frontier keep D B := by
  induction h with
  | @leaf X hx hz =>
    have he := (History.guide d (fun _ hv => hv)).absent _ hz
    unfold frontier
    rw [read_empty _ _ he]
    exact ⟨singleton_division hx,fun j _ => read_empty _ j he⟩
  | @node q f hl _ _ ih =>
    have ht := fun A ha => ih A ha (fun _ hx => hi _
      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A,ha,hx⟩)))
    have hs := d.front_round (hi _ (List.mem_cons_self ..)) keep ht
    have he : frontier keep D q.top = _ := hs n (card_le_n _)
    constructor
    · rw [he]
      split
      · exact singleton_division hl.nonempty
      · exact hl.bind (fun _ ha => (ht _ ha).1)
    · exact fun j hj => (hs j hj).trans he.symm
end History
end ConstrainedForest.Strata

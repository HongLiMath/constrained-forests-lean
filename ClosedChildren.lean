import ReserveBalance
/-! Closed terminal sets are precisely unions of children. Their rank counts the included children. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Book n} {j : Nat}

theorem Branch.Legal.rank_part (hl : q.Legal) (hu : Subfamily q.kids U) :
    q.classes.rank (unite U) = (U.length:Rat) := by
  rw [q.classes_eq,←(hl.limit hu).rank_sum _ (fun _ ha _ hb _ _ hx hy he =>
    hl.same_set (hu.incl _ ha) (hu.incl _ hb) hx hy he)]
  have he : ∀ A ∈ U, (atoms q.kids).rank A = 1 := by
    intro A ha
    obtain ⟨x,hx⟩ := hl.live _ (hu.incl _ ha)
    exact Blocks.rank_one _ hx (fun _ hy => hl.together (hu.incl _ ha) hx hy)
  rw [rs_congr he,rs_const,Rat.mul_one]

theorem Branch.Legal.closed_children (hl : q.Legal) (hc : ClosedOn q.top q.classes A)
    (hv : Live A) : ∃ U, Subfamily q.kids U ∧ 0 < U.length ∧ unite U=A := by
  let U := q.kids.filter (childBit A)
  have hi : Subfamily q.kids U := Subfamily.filtered hl.unique _
  rw [q.classes_eq] at hc
  have he : sub A (unite U) := by
    intro x hx
    obtain ⟨B,hb,hx'⟩ := hl.covers _ (hc.1 _ hx)
    exact in_unite.mpr ⟨_,List.mem_filter.mpr ⟨hb,List.any_eq_true.mpr
      ⟨x,mem_all _,(Bool.and_eq_true _ _).mpr ⟨hx',hx⟩⟩⟩,hx'⟩
  have hh : sub (unite U) A := by
    apply unite_sub
    intro B hb y hy
    obtain ⟨hb',hk⟩ := List.mem_filter.mp hb
    obtain ⟨x,_,hx⟩ := List.any_eq_true.mp hk
    obtain ⟨hx',ha⟩ := (Bool.and_eq_true _ _).mp hx
    exact hc.2 _ _ ha (hl.below _ hb' _ hy) (hl.together hb' hx' hy)
  obtain ⟨x,hx⟩ := hv
  obtain ⟨B,hb,_⟩ := in_unite.mp (he _ hx)
  exact ⟨U,hi,List.length_pos_of_mem hb,BSet.ext (fun i => ⟨hh i,he i⟩)⟩
end ConstrainedForest.Strata

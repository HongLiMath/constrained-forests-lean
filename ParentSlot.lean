import PaidParent
/-! Every original child has a unique slot in a local refinement. The price cannot exceed the parent's. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Book n} {j : Nat}

theorem Layout.has_slot {x : Fin n} (h : Layout tip rule P L) (hp : P x=true) :
    tip P ∨ ∃ q ∈ L, ∃ A ∈ q.kids, tip A ∧ A x=true := by
  induction h with
  | leaf _ ht => exact Or.inl ht
  | @node q f hl _ _ ih =>
    obtain ⟨A,ha,hx⟩ := hl.covers x hp
    right
    rcases ih _ ha hx with ht|⟨r,hr,hh⟩
    · exact ⟨q,List.mem_cons_self,A,ha,ht,hx⟩
    · exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,hr⟩),hh⟩

theorem Refinement.child_slot (h : Refinement q L) (hl : q.Legal) (ha : A ∈ q.kids) :
    ∃ r ∈ L, A ∈ r.kids := by
  obtain ⟨x,hx⟩ := hl.live _ ha
  obtain ⟨r,hr,B,hb,hb',hy⟩ := (h.has_slot (hl.below _ ha x hx)).resolve_left
    (fun he => hl.strict_child he rfl)
  have hh := hl.separate A ha B hb' x hx hy
  exact ⟨r,hr,hh.symm ▸ hb⟩

theorem History.price_below (h : History u P L) (hq : q ∈ L) (hr : r ∈ L)
    (hs : sub q.top r.top) : q.p ≤ r.p := by
  obtain ⟨_,hl,he⟩ := h.member _ hq
  obtain ⟨x,y,hx,hy,ht⟩ := he.attained hl
  rw [←ht]
  exact (h.member _ hr).2.2.close x y (hs _ hx) (hs _ hy)
end ConstrainedForest.Strata

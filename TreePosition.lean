import CommonLevel
/-! Two distinct mergers are disjoint or one is contained in a single child of the other. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Book n} {j : Nat}

def Branch.Under (q r : Branch n) := ∃ A ∈ r.kids, sub q.top A

theorem Layout.position (h : Layout tip rule P L) (hq : q ∈ L) (hr : r ∈ L) :
    q=r ∨ q.Under r ∨ r.Under q ∨ disj q.top r.top := by
  induction h with
  | leaf => contradiction
  | @node v f hl _ hh ih =>
    rcases List.mem_cons.mp hq with he|ha
    · subst q
      rcases List.mem_cons.mp hr with he|hb
      · exact Or.inl he.symm
      · obtain ⟨A,hA,hm⟩ := List.mem_flatMap.mp hb
        exact .inr (.inr (.inl ⟨A,hA,((hh _ hA).member _ hm).1⟩))
    · obtain ⟨A,hA,hm⟩ := List.mem_flatMap.mp ha
      have hs := ((hh _ hA).member _ hm).1
      rcases List.mem_cons.mp hr with he|hb
      · subst r
        exact .inr (.inl ⟨A,hA,hs⟩)
      · obtain ⟨B,hB,hn⟩ := List.mem_flatMap.mp hb
        by_cases he : A=B
        · subst B;exact ih A hA hm hn
        · have ht := ((hh _ hB).member _ hn).1
          exact .inr (.inr (.inr fun x hx => Bool.eq_false_iff.mpr fun hy =>
            Bool.noConfusion ((hl.disjoint hA hB he x (hs _ hx)).symm.trans (ht _ hy))))

theorem Branch.Under.no_common (hs : q.Under r) (hl : q.Legal) (ht : r.Legal)
    (ha : A ∈ q.kids) (hb : A ∈ r.kids) : False := by
  obtain ⟨D,hd,hu⟩ := hs
  obtain ⟨x,hx⟩ := hl.live _ ha
  have he := ht.separate A hb D hd x hx (hu x (hl.below _ ha x hx))
  subst D
  exact hl.strict_child ha (BSet.ext fun x => ⟨hl.below _ ha x,hu x⟩)

theorem Layout.parent_unique (h : Layout tip rule P L) (hq : q ∈ L) (hr : r ∈ L)
    (ha : A ∈ q.kids) (hb : A ∈ r.kids) : q=r := by
  have h1 := (h.member _ hq).2.1
  have h2 := (h.member _ hr).2.1
  rcases h.position hq hr with he|he|he|he
  · exact he
  · exact False.elim (he.no_common h1 h2 ha hb)
  · exact False.elim (he.no_common h2 h1 hb ha)
  · obtain ⟨x,hx⟩ := h1.live _ ha
    exact Bool.noConfusion ((he x (h1.below _ ha x hx)).symm.trans (h2.below _ hb x hx))

theorem Layout.has_parent (h : Layout tip rule P L) (hq : q ∈ L)
    (he : q.top ≠ P) : ∃ r ∈ L, q.top ∈ r.kids := by
  induction h with
  | leaf => contradiction
  | @node v f _ _ _ ih =>
    obtain ⟨A,hA,hm⟩ := List.mem_flatMap.mp ((List.mem_cons.mp hq).resolve_left
      (fun hx => he (congrArg Branch.top hx)))
    by_cases hh : q.top=A
    · exact ⟨v,List.mem_cons_self,hh.symm ▸ hA⟩
    obtain ⟨r,hr,hh⟩ := ih A hA hm hh
    exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hA,hr⟩),hh⟩
end ConstrainedForest.Strata

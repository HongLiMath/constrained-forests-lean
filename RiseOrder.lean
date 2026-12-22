import AscentSum
/-! The child-parent incidences of one owner form a chain, with no repeated steps. -/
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

theorem rises_simple : (rises L).Nodup := by
  apply nodup_flat h.unique
  · intro r hr
    apply List.pairwise_map.mpr
    exact (h.member _ hr).2.1.unique.imp (fun hf he => hf (congrArg Rise.child he))
  intro r _ v _ i hi hj
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨B,_,hh⟩ := List.mem_map.mp hj
  exact (congrArg Rise.parent hh).symm

theorem ascent_simple (q : Branch n) : (ascent L q).Nodup := h.rises_simple.filter _

theorem step_sub (hi : i ∈ rises L) : sub i.child i.parent.top :=
  (h.member _ (rises_iff.mp hi).1).2.1.below _ (rises_iff.mp hi).2

omit h in
theorem child_block (hi : i ∈ rises L) : IsBlock P L i.child :=
  .inr ⟨_,rises_iff.mp hi⟩

theorem step_same (hi : i ∈ rises L) (hj : j ∈ rises L) (he : i.child=j.child) : i=j := by
  obtain ⟨hr,ha⟩ := rises_iff.mp hi
  obtain ⟨hv,hb⟩ := rises_iff.mp hj
  have hh := h.parent_unique hr hv ha (he.symm ▸ hb)
  cases i;cases j;simp_all only

theorem ascent_order (hq : q ∈ L) (hi : i ∈ ascent L q) (hj : j ∈ ascent L q) :
    i=j ∨ sub i.parent.top j.child ∨ sub j.parent.top i.child := by
  obtain ⟨hr,ha,hs⟩ := ascent_iff.mp hi
  obtain ⟨hv,hb,ht⟩ := ascent_iff.mp hj
  have hl := (h.member _ hr).2.1
  have hk := (h.member _ hv).2.1
  have hg := (h.member _ hq).2.1
  have h1 := sub_trans hs (hl.below _ ha)
  have h2 := sub_trans ht (hk.below _ hb)
  rcases h.position hr hv with he|⟨D,hd,hu⟩|⟨D,hd,hu⟩|hd
  · exact .inl (h.step_same (List.mem_filter.mp hi).1 (List.mem_filter.mp hj).1
      (same_child hl ha (he.symm ▸ hb) hg hs ht))
  · rw [same_child hk hb hd hg ht (sub_trans h1 hu)]
    exact .inr (.inl hu)
  · rw [same_child hl ha hd hg hs (sub_trans h2 hu)]
    exact .inr (.inr hu)
  · obtain ⟨x,hx⟩ := hg.nonempty
    exact False.elim (Bool.noConfusion ((hd x (h1 x hx)).symm.trans (h2 x hx)))

end Layout
end ConstrainedForest.Strata

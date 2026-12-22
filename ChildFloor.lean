import NestedBlocks
/-! Every positive-distance pair leaving a child of an original merger costs at least its price. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


theorem History.child_floor (h : History u P L) (hq : q ∈ L) (ha : A ∈ q.kids)
    {x y : Fin n} (hx : P x=true) (hy : P y=true) (hp : 0 < u x y)
    (he : A x≠A y) : q.p ≤ u x y := by
  obtain ⟨r,hr,ho⟩ := h.owned hx hy hp
  obtain ⟨_,hl,ht⟩ := h.member _ hq
  obtain ⟨_,hk,hu⟩ := h.member _ hr
  have hf : u x y=r.p := hu.price hk ho
  have hx' : r.top x=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ho).1).1
  have hy' : r.top y=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ho).1).2
  rw [hf]
  rcases h.position hq hr with hh | ⟨B,hb,hs⟩ | ⟨B,hb,hs⟩ | hd
  · rw [hh];exact Rat.le_refl
  · obtain ⟨i,k,hi,hm,hp'⟩ := ht.attained hl
    rw [←hp']
    exact hu.close _ _ (hk.below _ hb _ (hs _ hi)) (hk.below _ hb _ (hs _ hm))
  · by_cases hh : B=A
    · subst B
      exact False.elim (he ((hs _ hx').trans (hs _ hy').symm))
    have hd := hl.disjoint hb ha hh
    exact False.elim (he ((hd _ (hs _ hx')).trans (hd _ (hs _ hy')).symm))
  · have hz := disj_symm hd
    have hv (i) (hi : r.top i=true) : A i=false :=
      Bool.eq_false_iff.mpr fun hg => Bool.noConfusion ((hz _ hi).symm.trans (hl.below _ ha i hg))
    exact False.elim (he ((hv _ hx').trans (hv _ hy').symm))
end ConstrainedForest.Strata

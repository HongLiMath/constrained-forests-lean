import DisjointArrivals
/-! Two vertices have a common owner unless both lie in one zero tip. No separation by such a tip costs an ordinary edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


theorem Layout.owner_or_flat (h : Layout (ZeroOn u) rule P L) {x y : Fin n}
    (hx : P x=true) (hy : P y=true) :
    (∃ r ∈ L, r.owns (some x) (some y)=true) ∨
    ∃ A, IsBlock P L A ∧ ZeroOn u A ∧ A x=true ∧ A y=true := by
  induction h with
  | leaf _ ht => exact .inr ⟨_,.inl rfl,ht,hx,hy⟩
  | @node r f hl _ _ ih =>
    obtain ⟨A,ha,hx'⟩ := hl.covers x hx
    obtain ⟨B,hb,hy'⟩ := hl.covers y hy
    by_cases he : A=B
    · subst B
      rcases ih A ha hx' hy' with ⟨v,hv,hm⟩|⟨D,hd,hz,hu,hw⟩
      · exact .inl ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,hv⟩),hm⟩
      refine .inr ⟨_,?_,hz,hu,hw⟩
      rcases hd with rfl|⟨v,hv,hd⟩
      · exact .inr ⟨_,List.mem_cons_self,ha⟩
      exact .inr ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,hv⟩),hd⟩
    exact .inl ⟨_,List.mem_cons_self,hl.owns_of ha hb he hx' hy'⟩

theorem Layout.all_constant {X : Mask n} (h : Layout tip rule P L)
    (hz : ∀ A, sub A P → Live A → tip A → FG.Constant (verts A) X)
    (hf : ∀ r ∈ L, (∀ A ∈ r.kids, FG.Constant (verts A) X) → FG.Constant (verts r.top) X) :
    FG.Constant (verts P) X := by
  induction h with
  | leaf hl ht => exact hz _ (sub_refl _) hl ht
  | @node r f hl _ _ ih =>
    apply hf _ List.mem_cons_self
    intro A ha
    exact ih A ha (fun D hd => hz D (sub_trans hd (hl.below _ ha))) fun v hv =>
      hf _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A,ha,hv⟩))
end ConstrainedForest.Strata

import BorderSides
/-! The lowest common merger in any layout is unique; every positive-distance pair has one. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Book n} {j : Nat}

open Off

theorem Layout.owned (h : Layout (ZeroOn u) rule P L) {x y : Fin n}
    (hx : P x=true) (hy : P y=true) (hp : 0 < u x y) :
    ∃ q ∈ L, q.owns (some x) (some y)=true := by
  induction h with
  | leaf _ ht => rw [ht _ _ hx hy] at hp;exact False.elim (Rat.lt_irrefl hp)
  | @node q f hl _ _ ih =>
    obtain ⟨A,ha,hx'⟩ := hl.covers x hx
    obtain ⟨B,hb,hy'⟩ := hl.covers y hy
    by_cases he : A=B
    · subst B
      obtain ⟨r,hr,ht⟩ := ih A ha hx' hy'
      exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,hr⟩),ht⟩
    · exact ⟨q,List.mem_cons_self,hl.owns_of ha hb he hx' hy'⟩

theorem Branch.separated {x y : Node n} (he : q.owns x y=true) (ha : A ∈ q.kids)
    (hx : up A x=true) (hy : up A y=true) : False := by
  have hh := (Bool.and_eq_true _ _).mp he
  have ht : q.kids.any (fun C => both C x y)=true :=
    List.any_eq_true.mpr ⟨A,ha,(Bool.and_eq_true _ _).mpr ⟨hx,hy⟩⟩
  simp [ht] at hh

theorem Layout.unique_owner (h : Layout tip rule P L) {x y : Node n}
    (hq : q ∈ L) (hr : r ∈ L) (he : q.owns x y=true) (hf : r.owns x y=true) : q=r := by
  have h1 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp he).1
  have h2 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hf).1
  rcases h.position hq hr with ht|⟨A,ha,hs⟩|⟨A,ha,hs⟩|hd
  · exact ht
  · exact False.elim (Branch.separated hf ha (up_sub hs _ h1.1) (up_sub hs _ h1.2))
  · exact False.elim (Branch.separated he ha (up_sub hs _ h2.1) (up_sub hs _ h2.2))
  · cases x with
    | none => exact Bool.noConfusion h1.1
    | some x => exact Bool.noConfusion ((hd x h1.1).symm.trans h2.1)
end ConstrainedForest.Strata

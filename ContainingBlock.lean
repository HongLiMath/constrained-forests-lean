import PlainTrace
/-! Any block containing an ordinary edge is the top of a source. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {F : Branch n → Graph (Fin n)} {D : Book n} {keep : Mask n → Bool}

namespace Layout
variable (h : Layout tip rule P L)
include h

theorem block_head (ha : IsBlock P L A) (hq : q ∈ L) (hs : sub q.top A) :
    ∃ r ∈ L, r.top=A := by
  obtain ⟨D,hd,hi,hv⟩ := h.find_block ha
  have ht := hv q hq hs
  cases hd with
  | leaf => contradiction
  | @node r f _ _ _ => exact ⟨r,hi r List.mem_cons_self,rfl⟩

theorem block_order (ha : IsBlock P L A) (hb : IsBlock P L B) :
    sub A B ∨ sub B A ∨ disj A B := by
  rcases ha with rfl|⟨q,hq,hA⟩
  · exact .inr (.inl (h.subset_block hb))
  rcases hb with rfl|⟨r,hr,hB⟩
  · exact .inl (h.subset_block (.inr ⟨q,hq,hA⟩))
  have hl := (h.member _ hq).2.1
  have hk := (h.member _ hr).2.1
  have hs := hl.below _ hA
  have ht := hk.below _ hB
  rcases h.position hq hr with hqr|⟨U,hu,he⟩|⟨U,hu,he⟩|hd
  · subst r
    by_cases hn : A=B
    · exact .inl (hn ▸ sub_refl _)
    · exact .inr (.inr (hl.disjoint hA hB hn))
  · by_cases hn : U=B
    · subst U;exact .inl (sub_trans hs he)
    · exact .inr (.inr fun i hi => hk.disjoint hu hB hn i (he i (hs i hi)))
  · by_cases hn : U=A
    · subst U;exact .inr (.inl (sub_trans ht he))
    · exact .inr (.inr (disj_symm fun i hi => hl.disjoint hu hA hn i (he i (ht i hi))))
  · exact .inr (.inr fun i hi => Bool.eq_false_iff.mpr fun hh =>
      Bool.noConfusion ((hd i (hs i hi)).symm.trans (ht i hh)))

theorem block_owner {a b : Fin n} (ha : IsBlock P L A)
    (hq : q ∈ L) (he : q.owns (some a) (some b)=true)
    (hx : A a=true) (hy : A b=true) : sub q.top A := by
  rcases ha with rfl|⟨r,hr,hA⟩
  · exact (h.member _ hq).1
  have hl := (h.member _ hr).2.1
  have ht : q.top a=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp he).1).1
  rcases h.position hq hr with hqr|⟨U,hu,hs⟩|⟨U,hu,hs⟩|hd
  · subst r;exact False.elim (Branch.separated he hA hx hy)
  · rw [hl.separate A hA U hu a hx (hs _ ht)]
    exact hs
  · exact False.elim (Branch.separated he hu (hs a (hl.below _ hA _ hx)) (hs b (hl.below _ hA _ hy)))
  · exact False.elim (Bool.noConfusion ((hd a ht).symm.trans (hl.below _ hA a hx)))
end Layout
end ConstrainedForest.Strata

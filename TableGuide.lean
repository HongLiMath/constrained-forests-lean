import RebuildTable
/-! Every lookup in a hierarchy has a unique value, and a zero leaf has no record. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

theorem transfer_mem {α : Type} {x : α} {S T : List α}
    (he : ∀ f : α → Rat, rs S f = rs T f) (hx : x ∈ S) : x ∈ T := by
  classical
  by_cases ht : x ∈ T
  · exact ht
  · have ha := rs_ge (f:=fun a => ind (decide (a=x))) (fun _ _ => ind_nonneg _) hx
    rw [he,rs_eq_zero] at ha
    · simp at ha
      exact False.elim ((by decide +kernel : ¬(1:Rat) ≤ 0) ha)
    · intro a ha' 
      have hn : a ≠ x := by rintro rfl; exact ht ha'
      simp [hn]

theorem Layout.top_inj (h : Layout tip rule P L) (hq : q ∈ L) (hr : r ∈ L)
    (ht : r.top = q.top) : r=q := by
  obtain ⟨G,hG⟩ := descend_key (fun a => [a]) h.distinct_tops
  have he : [r]=[q] := (hG _ hr).symm.trans ((congrArg G ht).trans (hG _ hq))
  exact List.singleton_inj.mp he

structure Guide (u : Table n) (D : Book n) : Prop where
  distinct : ∀ q ∈ D, ∀ r ∈ D, r.top=q.top → r=q
  absent : ∀ A, ZeroOn u A → ∀ q ∈ D, q.top ≠ A

variable {D : Book n}
theorem History.guide (h : History u P L) (he : InSet L D) : Guide u D := by
  refine ⟨fun _ hq _ hr => h.top_inj (he _ hq) (he _ hr),?_⟩
  rintro A ha q hq rfl
  obtain ⟨_,hl,hp⟩ := h.member _ (he _ hq)
  obtain ⟨x,y,hx,hy,hv⟩ := hp.attained hl
  exact (Rat.ne_of_lt hp.pos) ((ha _ _ hx hy).symm.trans hv)
end ConstrainedForest.Strata

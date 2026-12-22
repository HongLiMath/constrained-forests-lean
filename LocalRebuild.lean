import FirstFiltered
/-! Reconstruction also works on local books with arbitrary original children as tips. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Book n} {j : Nat}
theorem Layout.trace_table (h : Layout tip rule P L)
    (ha : ∀ A, tip A → ∀ q ∈ D, q.top ≠ A)
    (hu : ∀ q ∈ D, ∀ r ∈ D, r.top=q.top → r=q)
    (hi : InSet D L)
    (hj : card P ≤ j) : readTree (traversal D j) P = L := by
  induction h generalizing j with
  | leaf _ ht => exact traverse_empty (ha _ ht) _
  | @node q f hl hp hs ih =>
    have hq := hi q (List.mem_cons_self ..)
    cases j with
    | zero =>
      have he := hl.smaller hl.many hl.first_mem
      omega
    | succ j =>
      rw [traverse_step hq (hu _ hq)]
      have he : q.kids.flatMap (readTree (traversal D j)) = q.kids.flatMap f := by
        apply flat_congr
        intro A ha
        have ht := hl.smaller hl.many ha
        exact ih A ha (fun r hr => hi r (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨_,ha,hr⟩))) (by omega)
      rw [he,List.take_of_length_le (length_included (Layout.node hl hp hs).unique hi)]


theorem Layout.avoids_tip (h : Layout (fun A => A ∈ V) rule P L) (hd : Division P V)
    (ha : A ∈ V) (hq : q ∈ L) : q.top ≠ A := by
  rintro rfl
  have hl := (h.member q hq).2.1
  have ht := hl.first_mem
  obtain ⟨x,hx⟩ := hl.live _ ht
  obtain ⟨_,hh,_⟩ := h.child_tree hq ht
  obtain ⟨B,hb,hx',hs⟩ := hh.end_at hx
  have he := hd.separate q.top ha B hb _ (hl.below _ ht _ hx) hx'
  subst B
  exact hl.strict_child ht (BSet.ext fun i => ⟨hl.below _ ht i,hs i⟩)

theorem Layout.local_rebuild (h : Layout (fun A => A ∈ V) rule P L)
    (hd : Division P V) (he : ∀ f : Branch n → Rat, rs L f = rs D f) :
    rebuild D P = L := by
  have hi : InSet L D := fun _ hx => transfer_mem (fun f => (he f).symm) hx
  exact h.trace_table (fun _ ha _ hq => h.avoids_tip hd ha (hi _ hq))
    (fun _ hq _ hr => h.top_inj (hi _ hq) (hi _ hr))
    (fun _ hx => transfer_mem he hx) (card_le_n P)

theorem Layout.local_splice {F : Branch n → Book n}
    (h : Layout (fun A => A ∈ V) rule P L) (hd : Division P V)
    (hf : ∀ q ∈ L, Layout (fun A => A ∈ q.kids) rule' q.top (F q)) :
    Layout (fun A => A ∈ V) rule' P (splice P L F) ∧
    ∀ f : Branch n → Rat, rs (splice P L F) f = rs (L.flatMap F) f := by
  obtain ⟨R,hR,he⟩ := h.replace_exists hf
  rw [splice,hR.local_rebuild hd he]
  exact ⟨hR,he⟩
end ConstrainedForest.Strata

import TableGuide
/-! The capped table recovers every subtree once the number of rounds reaches its cardinality. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Book n} {j : Nat}
theorem Guide.trace (hg : Guide u D) (h : History u P L) (hi : InSet D L)
    (hj : card P ≤ j) : readTree (traversal D j) P = L := by
  induction h generalizing j with
  | leaf _ ht => exact traverse_empty (hg.absent _ ht) _
  | @node q f hl hp hs ih =>
    have hq := hi q (List.mem_cons_self ..)
    cases j with
    | zero =>
      have he := hl.smaller hl.many hl.first_mem
      omega
    | succ j =>
      rw [traverse_step hq (hg.distinct _ hq)]
      have he : q.kids.flatMap (readTree (traversal D j)) = q.kids.flatMap f := by
        apply flat_congr
        intro A ha
        have ht := hl.smaller hl.many ha
        exact ih A ha (fun r hr => hi r (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨_,ha,hr⟩))) (by omega)
      rw [he,List.take_of_length_le (length_included (Layout.node hl hp hs).unique hi)]

theorem History.rebuilt (h : History u P L) (he : ∀ f : Branch n → Rat, rs L f = rs D f) :
    rebuild D P = L :=
  (h.guide (fun _ hx => transfer_mem (fun f => (he f).symm) hx)).trace h
    (fun _ hx => transfer_mem he hx) (card_le_n P)

def splice (P : Mask n) (L : Book n) (F : Branch n → Book n) :=
  rebuild (L.flatMap F) P

theorem History.spliced {F : Branch n → Book n} (h : History u P L)
    (hf : ∀ q ∈ L, Refinement q (F q)) :
    History u P (splice P L F) ∧
    ∀ g : Branch n → Rat, rs (splice P L F) g = rs L (fun q => rs (F q) g) := by
  obtain ⟨R,hR,he⟩ := History.replace_exists h hf
  rw [splice,hR.rebuilt he]
  exact ⟨hR,fun g => (he g).trans (rs_flat _ _ _)⟩
end ConstrainedForest.Strata

#print axioms ConstrainedForest.Strata.History.spliced

import TipMass
/-! The leaves of any local refinement are exactly its indivisible original children. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

abbrev Refinement (q : Branch n) (L : Book n) :=
  Layout (fun A => A ∈ q.kids) (fun r => r.p=q.p) q.top L

namespace Layout
variable (h : Layout tip rule B L)
include h
theorem end_at {x : Fin n} (hx : B x = true) : ∃ A, tip A ∧ A x = true ∧ sub A B := by
  induction h with
  | leaf _ ht => exact ⟨_,ht,hx,sub_refl _⟩
  | @node q f hl _ _ ih =>
    obtain ⟨C,hc,hx'⟩ := hl.covers _ hx
    obtain ⟨A,ha,hy,hs⟩ := ih C hc hx'
    exact ⟨A,ha,hy,sub_trans hs (hl.below _ hc)⟩

theorem child_tree (hr : r ∈ L) (ha : A ∈ r.kids) :
    ∃ R, Layout tip rule A R ∧ InSet L R := by
  induction h with
  | leaf => simp at hr
  | @node q f hl _ hs ih =>
    rcases List.mem_cons.mp hr with rfl|hx
    · exact ⟨_,hs _ ha,fun _ hm =>
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,hm⟩)⟩
    · obtain ⟨C,hc,hh⟩ := List.mem_flatMap.mp hx
      obtain ⟨R,hR,hi⟩ := ih _ hc hh
      exact ⟨R,hR,fun _ hm => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hc,hi _ hm⟩)⟩

theorem telescoping (hd : Division P V) (ht : ∀ A, tip A → A ∈ V) (f : Mask n → Rat) :
    rs L (fun r => f r.top-rs r.kids f) = f B-tipMass V f B := by
  have he := h.lift_sum (fun X => f X-tipMass V f X)
    (fun A _ _ ha => by dsimp only; rw [hd.tip_kid _ (ht A ha)]; grind)
  dsimp only at he
  rw [← he]
  apply rs_congr
  intro r hr
  have hl := (h.member r hr).2.1
  rw [rs_sub,hl.tip_split]
  grind
end Layout
end ConstrainedForest.Strata

import SampledTree
/-! Locate the actual subbook at a child or merger, including the zero tips. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {F : Branch n → Graph (Fin n)} {D : Book n} {keep : Mask n → Bool}

def IsBlock (P : Mask n) (L : Book n) (A : Mask n) : Prop :=
  A=P ∨ ∃ q ∈ L, A ∈ q.kids

namespace Layout
variable (h : Layout tip rule P L)
include h

theorem is_block (hq : q ∈ L) : IsBlock P L q.top :=
  (Classical.em (q.top=P)).imp_right fun hn => h.has_parent hq hn

theorem subset_block (ha : IsBlock P L A) : sub A P := by
  rcases ha with rfl|⟨q,hq,hm⟩
  · exact sub_refl _
  · exact sub_trans ((h.member _ hq).2.1.below _ hm) (h.member _ hq).1

theorem find_block (ha : IsBlock P L A) :
    ∃ D, Layout tip rule A D ∧ InSet L D ∧ (∀ r ∈ L, sub r.top A → r ∈ D) := by
  induction h with
  | leaf hl hz =>
    rcases ha with rfl|⟨_,hh,_⟩
    · exact ⟨_,.leaf hl hz,fun _ hh => hh,fun _ hh _ => hh⟩
    · contradiction
  | @node q f hl hr hh ih =>
    by_cases he : A=q.top
    · subst A
      exact ⟨_,.node hl hr hh,fun _ ht => ht,fun _ ht _ => ht⟩
    have hb : ∃ B ∈ q.kids, IsBlock B (f B) A := by
      obtain ⟨r,h1,h2⟩ := ha.resolve_left he
      rcases List.mem_cons.mp h1 with rfl|h1
      · exact ⟨_,h2,.inl rfl⟩
      · obtain ⟨B,hb,hm⟩ := List.mem_flatMap.mp h1
        exact ⟨B,hb,.inr ⟨r,hm,h2⟩⟩
    obtain ⟨B,hB,ha'⟩ := hb
    obtain ⟨D,hD,hm,hc⟩ := ih B hB ha'
    have hs := (hh _ hB).subset_block ha'
    refine ⟨D,hD,fun i hi => List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨_,hB,hm i hi⟩),?_⟩
    intro r h1 h2
    rcases List.mem_cons.mp h1 with rfl|h1
    · exact False.elim (hl.strict_child hB (BSet.ext fun x =>
        ⟨hl.below _ hB x,sub_trans h2 hs x⟩))
    · obtain ⟨C,hC,hr'⟩ := List.mem_flatMap.mp h1
      obtain ⟨x,hx⟩ := ((hh _ hC).member _ hr').2.1.nonempty
      have he' := hl.separate C hC B hB x (((hh _ hC).member _ hr').1 x hx) (hs x (h2 x hx))
      subst C
      exact hc r hr' h2

end Layout
end ConstrainedForest.Strata

import WideLegal
/-! A forest is an ordered list of subtrees with the indicated root masks. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

inductive Canopy (tip : Mask n → Prop) (rule : Branch n → Prop) :
    List (Mask n) → Book n → Prop
  | nil : Canopy tip rule [] []
  | cons {A L V R} (ht : Layout tip rule A L) (hs : Canopy tip rule V R) :
      Canopy tip rule (A::V) (L++R)

namespace Canopy
theorem one (ha : Layout tip rule A L) : Canopy tip rule [A] L := by
  simpa using (Canopy.cons ha Canopy.nil)
theorem only (h : Canopy tip rule [A] L) : Layout tip rule A L := by
  cases h with
  | cons hl hs =>
    cases hs
    simpa using hl
theorem append (h : Canopy tip rule V L) (k : Canopy tip rule U R) :
    Canopy tip rule (V++U) (L++R) := by
  induction h with
  | nil => exact k
  | cons ht _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact cons ht ih

theorem join {α : Type} {f : α → List (Mask n)} {g : α → Book n} {S : List α}
    (h : ∀ a ∈ S, Canopy tip rule (f a) (g a)) :
    Canopy tip rule (S.flatMap f) (S.flatMap g) := by
  induction S with
  | nil => exact nil
  | cons a S ih =>
    exact (h a (List.mem_cons_self ..)).append
      (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

theorem to_map (h : Canopy tip rule V L) (hd : V.Nodup) :
    ∃ f : Mask n → Book n, (∀ A ∈ V, Layout tip rule A (f A)) ∧ L=V.flatMap f := by
  induction h with
  | nil => exact ⟨fun _ => [],by simp,rfl⟩
  | @cons A K V R ht _ ih =>
    obtain ⟨hne,hv⟩ := List.nodup_cons.mp hd
    obtain ⟨f,hf,he⟩ := ih hv
    let F := fun B => if B=A then K else f B
    have hg : ∀ B ∈ V, F B=f B := by
      intro B hb
      have hn : B ≠ A := by rintro rfl; contradiction
      simp [F,hn]
    refine ⟨F,?_,?_⟩
    · intro B hb
      rcases List.mem_cons.mp hb with rfl|hh
      · simpa [F] using ht
      · rw [hg _ hh]
        exact hf _ hh
    · rw [he,List.flatMap_cons,flat_congr hg]
      simp [F]
theorem finish (h : Canopy tip rule q.kids L) (hl : q.Legal) (hr : rule q) :
    Layout tip rule q.top (q::L) := by
  obtain ⟨_,hf,he⟩ := h.to_map hl.unique
  rw [he]
  exact Layout.node hl hr hf
end Canopy
end ConstrainedForest.Strata

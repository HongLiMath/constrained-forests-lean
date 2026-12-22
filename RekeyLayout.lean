import ResidualBudget
/-! Preorder concatenation with a distinct child key for each entry. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {α β γ : Type} {X : List α}
theorem descend_key [DecidableEq β] {key : α → β} (f : α → List γ)
    (hd : (X.map key).Nodup) : ∃ g : β → List γ, ∀ x ∈ X, g (key x) = f x := by
  induction X with
  | nil => exact ⟨fun _ => [],by simp⟩
  | cons x X ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    obtain ⟨g,hg⟩ := ih hd.2
    refine ⟨fun b => if b=key x then f x else g b,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have hn : key y ≠ key x := fun he => hd.1 (List.mem_map.mpr ⟨_,hy,he⟩)
      simp [hn,hg y hy]

theorem Layout.assemble {key : α → Mask n} {f : α → Book n} (hl : q.Legal) (hr : rule q)
    (he : q.kids = X.map key) (hs : ∀ x ∈ X, Layout tip rule (key x) (f x)) :
    Layout tip rule q.top (q :: X.flatMap f) := by
  have hd := hl.unique
  rw [he] at hd
  obtain ⟨g,hg⟩ := descend_key f hd
  have hx : q.kids.flatMap g = X.flatMap f := by
    rw [he,List.flatMap_map]
    exact flat_congr hg
  rw [← hx]
  refine Layout.node hl hr ?_
  intro D hD
  rw [he] at hD
  obtain ⟨x,hy,rfl⟩ := List.mem_map.mp hD
  rw [hg _ hy]
  exact hs _ hy
end ConstrainedForest.Strata

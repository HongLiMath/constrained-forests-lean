import PivotWeight
/-! A single graph scan over possible pivots supplies both sides of every recursive split. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
def fails (G : FG.Graph α) (S : List α) (x : α) :=
  !(linked (without S x) (induced (without S x) G))
def pivot (G : FG.Graph α) (S : List α) := S.find? (fails G S)

theorem pivot_failure (hd : S.Nodup) (he : pivot G S = some x) :
    x ∈ S ∧ ¬Joins (without S x) G := by
  refine ⟨List.mem_of_find?_eq_some he,?_⟩
  have hf : fails G S x = true := List.find?_some he
  rw [← join_test (without_sub hd x).unique G]
  exact fun hh => by simp [fails,hh] at hf

theorem pivot_none (hd : S.Nodup) (hl : 3 ≤ S.length) (he : pivot G S=none) :
    Intact S G := by
  have hh : ∀ a ∈ S, Joins (without S a) G := by
    intro a ha
    have ht := List.find?_eq_none.mp he a ha
    rw [← join_test (without_sub hd a).unique G]
    simpa [fails] using ht
  refine ⟨hd,?_,hh⟩
  intro X hx a ha b hb
  have ht : ∃ y ∈ S, y ≠ a ∧ y ≠ b := by
    apply Classical.byContradiction
    intro hn
    have hi : InSet [a,b] S := by
      intro y hy
      simp
      grind
    have := length_included hd hi
    simp at this
    omega
  obtain ⟨y,hy,hy1,hy2⟩ := ht
  exact hh y hy X (hx.restrict (without_sub hd y).incl) a
    (mem_without.mpr ⟨ha,Ne.symm hy1⟩) b (mem_without.mpr ⟨hb,Ne.symm hy2⟩)

theorem Sparse.find_pivot (s : Sparse V h w G t)
    (hn : ¬Evades V (safeEdges V G) 2) (hs : Subfamily V S) (hl : 22 ≤ S.length) :
    ∃ x, pivot G S = some x := by
  cases he : pivot G S with
  | some x => exact ⟨x,rfl⟩
  | none => exact False.elim (hn (s.large_escapes s.connected (pivot_none hs.unique (by omega) he) hs hl))
end ConstrainedForest.Cuts

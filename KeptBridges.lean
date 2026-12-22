import NestedPieces
/-! Connectivity through the original contracted tree after thinning
its slots. Preserving one witness for every adjacency suffices. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} {C : List (List α)} {V W U P Q : List α}
    {G : Graph α} {T : Graph (List α)} {a b : α}
def Clique (G : Graph α) (P : List α) := ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Adj G a b
def Retains (G : Graph α) (W P Q : List α) :=
  ∃ a ∈ P, a ∈ W ∧ ∃ b ∈ Q, b ∈ W ∧ Adj G a b

theorem single_clique (a : α) (G : Graph α) : Clique G [a] := by
  simp [Clique]
theorem Adj.clique (he : Adj G a b) : Clique G [a,b] := by
  intro x hx y hy hn
  simp at hx hy
  have hu := he.symm
  grind
theorem Retains.symm (h : Retains G W P Q) : Retains G W Q P := by
  obtain ⟨a,ha,hw,b,hb,hv,he⟩ := h
  exact ⟨b,hb,hv,a,ha,hw,he.symm⟩

theorem slots_join [DecidableEq α] (hc : Grouping V C)
    (ht : Tree C T) (hw : InSet V W) (hs : ∀ P ∈ C, Clique G P)
    (hk : ∀ P Q, Adj T P Q → Retains G W P Q) : Joins W G := by
  intro X hx
  let Y : BSet (List α) := fun P => P.any fun a => decide (a ∈ W) && X a
  have hy : ∀ P ∈ C, ∀ a ∈ P, a ∈ W → Y P = X a := by
    intro P hp a ha hw'
    apply Bool.eq_iff_iff.mpr
    simp only [Y,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
    constructor
    · rintro ⟨b,hb,hw'',he⟩
      by_cases h : a=b
      · rw [h,he]
      · exact (hx _ hw' _ hw'' (hs _ hp a ha b hb h)).trans he
    · exact fun h => ⟨a,ha,hw',h⟩
  have he : Stable T Y := by
    intro e hm
    obtain ⟨a,ha,hu,b,hb,hv,h⟩ := hk e.1 e.2 (.inl hm)
    rw [hy _ (ht.support _ hm).1 _ ha hu,hy _ (ht.support _ hm).2 _ hb hv]
    exact hx a hu b hv h
  intro a ha b hb
  obtain ⟨P,hp,hu⟩ := hc.cover _ (hw _ ha)
  obtain ⟨Q,hq,hv⟩ := hc.cover _ (hw _ hb)
  rw [← hy P hp _ hu ha,← hy Q hq _ hv hb]
  exact ht.connected Y he _ hp _ hq

theorem two_neighbors [DecidableEq α] (hd : degree G a = 2) {c d : α}
    (hb : Adj G a b) (hc : Adj G a c) (hne : b ≠ c) (he : Adj G a d) :
    d=b ∨ d=c := by
  obtain ⟨e,f,hf⟩ := degree_filter hd
  have h : ∀ x, Adj G a x → x=opposite a e ∨ x=opposite a f := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := hx.in_around
    simp [hf] at hi
    grind
  have h1 := h _ hb
  have h2 := h _ hc
  have h3 := h _ he
  grind
end ConstrainedForest.FG

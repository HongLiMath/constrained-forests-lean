import LeafArrows
/-! Simultaneous partial releases at leaves of the contracted tree. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] {C R : List (List α)} {V : List α}
    {G : Graph α} {T : Graph (List α)} {f : List α → List α}

theorem keep_intact (h : Grouping V C) (hr : InSet C R)
    (hf : ∀ A ∈ R, Subfamily A (f A)) :
    InSet (leftover V (R.map f)) (retain C R).flatten := by
  intro a ha
  obtain ⟨A,hA,ha'⟩ := List.mem_flatten.mp ha
  obtain ⟨hm,hn⟩ := mem_retain.mp hA
  refine mem_leftover.mpr ⟨(h.within _ hm).incl _ ha',?_⟩
  intro he
  obtain ⟨B,hB,hb⟩ := List.mem_flatten.mp he
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hB
  have heq := h.separate _ hm _ (hr _ hd) _ ha' ((hf _ hd).incl _ hb)
  exact hn (heq.symm ▸ hd)

theorem Within.in_graph {β : Type} {U : List β} {D S : Graph β}
    (t : Within U D S) {x y : β} (he : Adj S x y) : Adj D x y := by
  rcases he with he|he
  · exact t.legal _ he
  · exact (t.legal _ he).symm

theorem remainder_joins (h : Grouping V C) (hc : ∀ A ∈ C, Joins A G)
    (t : Within C (contract C G) T) (hr : InSet C R) (hl : ∀ A ∈ R, leaf T A = true)
    (hf : ∀ A ∈ R, Subfamily A (f A))
    (ho : ∀ A ∈ R, ∃ B ∈ C, outlet G f A B = true)
    (hi : Pointing.Independent (arrow C G f) R) : Joins (leftover V (R.map f)) G := by
  have ht : Joins (retain C R) T := by
    apply t.tree.prune (fun _ ha => (mem_retain.mp ha).1)
    intro A ha he
    exact hl _ (Classical.byContradiction (fun hn => he (mem_retain.mpr ⟨ha,hn⟩)))
  have hg := ht.add_edges (T:=contract C G) (fun _ _ _ _ he => t.in_graph he)
  apply (hg.inflated (fun _ ha => hc _ (mem_retain.mp ha).1)).attach (keep_intact h hr hf)
  intro a ha he
  obtain ⟨hv,hn⟩ := mem_leftover.mp ha
  obtain ⟨A,hA,hm⟩ := h.cover _ hv
  have hd : A ∈ R := Classical.byContradiction (fun hx =>
    he (List.mem_flatten.mpr ⟨A,mem_retain.mpr ⟨hA,hx⟩,hm⟩))
  exact arrow_kept hi ho hd hm (fun hx => hn
    (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨A,hd,rfl⟩,hx⟩))
end ConstrainedForest.FG

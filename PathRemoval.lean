import StartPath
/-! A completed walk creates no new entry vertices. Removing it costs
at least one distinct original entry. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] {V U P : List α} {T : Graph α} {v : α}
    {L : List (List α)}

theorem remove_sub (hd : U.Nodup) (P : List α) : Subfamily U (removePath U P) :=
  Subfamily.filtered hd _
theorem remove_shorter (hd : U.Nodup) (hv : v ∈ U) (hp : v ∈ P) :
    (removePath U P).length < U.length := by
  have he : InSet (without U v) (removePath U P) := by
    intro a ha
    obtain ⟨ha',hn⟩ := mem_removePath.mp ha
    exact mem_without.mpr ⟨ha',fun hh => hn (hh.symm ▸ hp)⟩
  exact Nat.lt_of_le_of_lt (length_included (remove_sub hd P).unique he) (without_shorter hd hv)

theorem Segment.visited (h : Segment T U v P) : v ∈ P := by
  obtain ⟨_,rfl⟩ := h.first
  exact List.mem_cons_self

theorem Segment.fewer (h : Segment T U v P) (hd : V.Nodup) (hv : v ∈ starts V T U) :
    (starts V T (removePath U P)).length < (starts V T U).length := by
  have hs : InSet (without (starts V T U) v) (starts V T (removePath U P)) := by
    intro a ha
    obtain ⟨hm,hu,b,hb,he,hn⟩ := start_iff.mp ha
    obtain ⟨ha',hp⟩ := mem_removePath.mp hu
    have hb' : b ∉ U := by
      intro hx
      have hm' : b ∈ P :=
        Classical.byContradiction (fun hh => hn (mem_removePath.mpr ⟨hx,hh⟩))
      exact hp (h.closed _ hm' _ ha' he.symm)
    exact mem_without.mpr ⟨start_iff.mpr ⟨hm,ha',b,hb,he,hb'⟩,
      fun hh => hp (hh.symm ▸ h.visited)⟩
  exact Nat.lt_of_le_of_lt (length_included (hd.sublist List.filter_sublist) hs)
    (without_shorter (hd.sublist List.filter_sublist) hv)

theorem prepend_path (hd : U.Nodup) (hp : Subfamily U P) (hv : v ∈ P)
    (h : Grouping (removePath U P) L) : Grouping U (P::L) := by
  have he : ∀ a ∈ P, a ∉ L.flatten := fun _ ha hh =>
    (mem_removePath.mp (h.pieces.flat.incl _ hh)).2 ha
  have hs := (h.pieces.enlarge (remove_sub hd P)).prepend hp ⟨v,hv⟩ he
  refine ⟨hs.unique,hs.nonempty,hs.within,?_,hs.separate⟩
  intro a ha
  by_cases ht : a ∈ P
  · exact ⟨P,List.mem_cons_self,ht⟩
  · obtain ⟨Q,hq,hm⟩ := h.cover _ (mem_removePath.mpr ⟨ha,ht⟩)
    exact ⟨Q,List.mem_cons_of_mem _ hq,hm⟩
end ConstrainedForest.FG

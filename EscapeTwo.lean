import CoverTwo
/-! In the stable case, an outside edge and a third outside vertex defeat any two proposed centers. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

theorem Intact.evades_two (h : Intact V G) (hm : 6 ≤ V.length)
    (he : OutsideEdge V G 2) : Evades V (safeEdges V G) 2 := by
  apply evades_of
  intro U hs hu hc
  obtain ⟨a,ha,b,hb,hne,hab,hau,hbu⟩ := he U hs hu
  obtain ⟨z,hz,hzo⟩ := fresh_from (U:=a::b::U) h.unique (by simp; omega)
  have hzu : z ∉ U := fun hx => hzo (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  have h3 : 3 ≤ V.length := by omega
  have hi : InSet (exceptPair V a b) U := fun v hv => in_exceptPair.mpr
    ⟨hs.incl _ hv,fun hv' => hau (hv' ▸ hv),fun hv' => hbu (hv' ▸ hv)⟩
  have hj : Joins (z::U) G := by
    apply (single_joins z G).attach (by simp [InSet])
    intro v hv hn
    have hv' := (List.mem_cons.mp hv).resolve_left (fun he => hn (by simp [he]))
    exact ⟨z,by simp,(h.both_centers h3 hu hc hz hzu hv').symm⟩
  have ht : Joins (exceptPair V a b) G := by
    apply hj.attach
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · simp at hzo
        simp [hz,hzo]
      · exact hi _ hv
    · intro v hv hn
      obtain ⟨c,hc',hg⟩ := h.some_center h3 hc (in_exceptPair.mp hv).1
        (fun he => hn (List.mem_cons_of_mem _ he))
      exact ⟨c,List.mem_cons_of_mem _ hc',hg⟩
  exact hbu ((hc _ ha _ hb (h.safe ⟨ha,hb,hne,hab,ht⟩)).resolve_left hau)
end ConstrainedForest.FG

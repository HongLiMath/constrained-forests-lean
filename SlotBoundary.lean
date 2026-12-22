import WalkCuts
/-! Only the consecutive boundary pair of a simple tree path can
support an adjacency across a prefix cut. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {T : Graph α} {V U L R : List α}
    {a b x y : α} {X : BSet α}

theorem Tree.separate_edge (t : Tree V T) (he : Adj T a b) :
    ∃ X : BSet α, X a ≠ X b ∧ ∀ u v, Adj T u v → X u ≠ X v →
        (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  suffices hh : ∀ i ∈ T, ∃ X : BSet α, X i.1 ≠ X i.2 ∧
      ∀ u v, Adj T u v → X u ≠ X v → (u,v)=i ∨ (v,u)=i by
    rcases he with h|h
    · obtain ⟨Y,hd,ht⟩ := hh _ h
      refine ⟨Y,hd,?_⟩
      intro u v hm hn
      rcases ht _ _ hm hn with h1|h1
      · exact .inl (Prod.mk.inj h1)
      · exact .inr (Prod.mk.inj h1).symm
    · obtain ⟨Y,hd,ht⟩ := hh _ h
      refine ⟨Y,Ne.symm hd,?_⟩
      intro u v hm hn
      rcases ht _ _ hm hn with h1|h1
      · exact .inr (Prod.mk.inj h1)
      · exact .inl (Prod.mk.inj h1).symm
  intro i hi
  obtain ⟨Y,hy⟩ := t.bridge hi
  refine ⟨Y,hy.crosses,?_⟩
  intro u v hm hn
  rcases hm with h|h
  · exact .inl ((hy.only h).mp hn)
  · exact .inr ((hy.only h).mp (Ne.symm hn))

theorem Tree.path_boundary (t : Tree V T)
    (hl : follows T L = true) (hr : follows T R = true)
    (ha : a ∈ L) (hb : b ∈ R) (he : Adj T a b) (hd : (L++R).Nodup)
    (hx : x ∈ L) (hy : y ∈ R) (hh : Adj T x y) : x=a ∧ y=b := by
  have hs := (List.nodup_append.mp hd).2.2
  obtain ⟨Y,hne,hu⟩ := t.separate_edge he
  have h1 : Constant L Y := by
    apply walk_constant hl
    intro u hm v hn hv
    apply Classical.byContradiction
    intro hn'
    rcases hu u v hv hn' with ⟨_,hvb⟩|⟨hub,_⟩
    · exact hs v hn b hb hvb
    · exact hs u hm b hb hub
  have h2 : Constant R Y := by
    apply walk_constant hr
    intro u hm v hn hv
    apply Classical.byContradiction
    intro hn'
    rcases hu u v hv hn' with ⟨hua,_⟩|⟨_,hva⟩
    · exact hs a ha u hm hua.symm
    · exact hs a ha v hn hva.symm
  have hd' : Y x ≠ Y y := by rw [h1 _ hx _ ha,h2 _ hy _ hb]; exact hne
  exact (hu _ _ hh hd').resolve_right (fun h => hs x hx b hb h.1)
end ConstrainedForest.FG

import JointPlan
/-! Pull a cycle class back to the owners and choose a deepest witnessing block among finitely many edges. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} {X : List α} {Y : List β} {f : α → β}

theorem map_preimage (h : InSet (X.map f) Y) :
    ∃ Z : List α, InSet X Z ∧ Y=Z.map f := by
  induction Y with
  | nil => exact ⟨[],fun _ he => False.elim (by contradiction),rfl⟩
  | cons y Y ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h y List.mem_cons_self)
    obtain ⟨Z,hz,rfl⟩ := ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))
    exact ⟨x::Z,fun _ he => (List.mem_cons.mp he).elim (fun hc => hc.symm ▸ hx) (hz _),rfl⟩

theorem min_witness {E : α → β → Prop} (p : β → Rat)
    (hn : ∃ x, x ∈ X) (h : ∀ x ∈ X, ∃ y, E x y) :
    ∃ x ∈ X, ∃ y, E x y ∧ ∀ u ∈ X, ∃ v, E u v ∧ p y ≤ p v := by
  induction X with
  | nil => obtain ⟨_,hx⟩ := hn;contradiction
  | cons x X ih =>
    obtain ⟨y,hy⟩ := h x List.mem_cons_self
    by_cases ht : ∃ z, z ∈ X
    · obtain ⟨z,hz,v,hv,hh⟩ := ih ht (fun _ he => h _ (List.mem_cons_of_mem _ he))
      by_cases he : p y ≤ p v
      · refine ⟨x,List.mem_cons_self,y,hy,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨_,hy,Rat.le_refl⟩
        obtain ⟨b,hb,hp⟩ := hh a ha
        exact ⟨_,hb,Rat.le_trans he hp⟩
      refine ⟨z,List.mem_cons_of_mem _ hz,v,hv,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨_,hy,Rat.le_of_lt (Rat.not_le.mp he)⟩
      exact hh a ha
    refine ⟨x,List.mem_cons_self,y,hy,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨_,hy,Rat.le_refl⟩
    exact False.elim (ht ⟨_,ha⟩)
end ConstrainedForest

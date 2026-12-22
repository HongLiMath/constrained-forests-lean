import PruneOffers
/-! Removing an entry of the final list uncovers its private test, even when the original list has duplicates. -/
set_option autoImplicit false
namespace ConstrainedForest.ShortCover
variable {α β : Type} {X Y F : List α} {Q : List β} {e f : α} {q r : β} {p : β → α → Bool}


theorem scan_private :
    (scan Q p F X).Nodup ∧ ∀ e ∈ scan Q p F X, ∃ q ∈ Q, p q e=true ∧
      (∀ f ∈ F, p q f=false) ∧ (∀ f ∈ scan Q p F X, f≠e → p q f=false) := by
  induction X generalizing F with
  | nil => simp [scan]
  | cons e X ih =>
    rw [scan]
    split
    · rename_i hx
      obtain ⟨q,hq,he,hf⟩ := needs_iff.mp hx
      obtain ⟨hd,hh⟩ := ih (F:=e::F)
      have hn : e ∉ scan Q p (e::F) X := fun hm =>
        Bool.noConfusion ((hf _ (List.mem_append_right F (scan_sub _ hm))).symm.trans he)
      refine ⟨List.nodup_cons.mpr ⟨hn,hd⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · refine ⟨q,hq,he,(fun u hu => hf u (List.mem_append_left _ hu)),?_⟩
        intro v hv hv'
        exact hf v (List.mem_append_right F
          (scan_sub v ((List.mem_cons.mp hv).resolve_left hv')))
      obtain ⟨b,hb,hx,hu,hv⟩ := hh a ha
      refine ⟨b,hb,hx,(fun u he => hu _ (List.mem_cons_of_mem _ he)),?_⟩
      intro v hc hn'
      rcases List.mem_cons.mp hc with rfl|hc
      · exact hu _ List.mem_cons_self
      exact hv v hc hn'
    exact ih (F:=F)

theorem chosen : Subfamily X (choose Q p X) := ⟨scan_private.1,scan_sub⟩

theorem chosen_hits (hq : q ∈ Q) (he : e ∈ X) (ht : p q e=true) :
    ∃ f ∈ choose Q p X, p q f=true := scan_hits hq he ht (fun _ ha => by contradiction)

theorem private_test (he : e ∈ choose Q p X) :
    ∃ q ∈ Q, p q e=true ∧ ∀ f ∈ choose Q p X, f≠e → p q f=false := by
  obtain ⟨q,hq,ha,_,hb⟩ := scan_private.2 _ he
  exact ⟨q,hq,ha,hb⟩
#print axioms private_test
end ConstrainedForest.ShortCover

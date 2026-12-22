import DeleteColor
/-! A split separating two vertices has a crossing edge on their tree path. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable [DecidableEq α]
namespace Tree
variable (h : Tree V T)
include h
theorem barrier_aux (hx : x ∈ V) (hy : y ∈ V) (L : Graph α)
    (hl : ∀ i ∈ T, X i.1 ≠ X i.2 → i ∈ L)
    (hs : ∀ i ∈ L, i ∈ T → shore V T i x=shore V T i y) :
    X x=X y := by
  induction L generalizing X with
  | nil =>
    apply h.connected X _ _ hx _ hy
    intro i hi
    exact Classical.byContradiction fun hn => (List.not_mem_nil (hl _ hi hn))
  | cons e L ih =>
    have hh : ∀ i ∈ L, i ∈ T → shore V T i x=shore V T i y :=
      fun _ hi => hs _ (List.mem_cons_of_mem _ hi)
    by_cases he : e ∈ T ∧ X e.1 ≠ X e.2
    · have hc := h.fundamental he.1
      have hz : mixCut X (shore V T e) x=mixCut X (shore V T e) y := by
        apply ih _ hh
        intro i hi hn
        by_cases ht : i=e
        · subst i
          exact False.elim (hn ((parity_eq _ _ _ _).mpr
            (iff_of_true he.2 hc.crosses)))
        · apply (List.mem_cons.mp (hl _ hi ?_)).resolve_left ht
          intro h'
          exact hn ((parity_eq _ _ _ _).mpr (iff_of_false
            (fun g => g h') (fun g => g (hc.others _ hi ht))))
      exact Classical.byContradiction fun hn =>
        (parity_eq _ _ _ _).mp hz |>.mp hn (hs _ List.mem_cons_self he.1)
    · apply ih _ hh
      intro i hi hn
      exact (List.mem_cons.mp (hl _ hi hn)).resolve_left fun he' =>
        he (he' ▸ And.intro hi hn)

theorem barrier (hx : x ∈ V) (hy : y ∈ V) (hn : X x ≠ X y) :
    ∃ i ∈ T, X i.1 ≠ X i.2 ∧ shore V T i x ≠ shore V T i y := by
  apply Classical.byContradiction
  intro hh
  apply hn
  apply h.barrier_aux hx hy (T.filter (straddles X))
  · exact fun _ hi he => List.mem_filter.mpr ⟨hi,straddles_eq.mpr he⟩
  · intro i hi ht
    exact Classical.byContradiction fun he => hh
      ⟨i,ht,straddles_eq.mp (List.mem_filter.mp hi).2,he⟩

end Tree
end ConstrainedForest.FG

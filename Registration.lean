import Adapted
/-! Registration before and after fixing a variable in increasing order of rank. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α}
    {p m e : α → Law β} {d : β} {ρ : α → Nat} {s t : α → β}
    {f g : (α → Law β) → Rat}

variable [DecidableEq α]
    {P Q : α → (α → β) → (α → Law β) → Rat}


def queue (X : List α) (ρ : α → Nat) := X.mergeSort (fun i j => decide (ρ i ≤ ρ j))

structure Pending (X : List α) (ρ : α → Nat) (p m : α → Law β) (Y : List α) : Prop where
  narrows : Narrower X p m
  inside : InSet X Y
  simple : Y.Nodup
  ordered : Y.Pairwise (fun i j => ρ i ≤ ρ j)
  later : ∀ i ∈ Y, ∀ j ∈ X, ρ i < ρ j → j ∈ Y
  fresh : ∀ i ∈ Y, m i=p i
  fixed : ∀ i ∈ X, i ∉ Y → ∃ x, m i=pure x

omit [DecidableEq α] in
theorem initial (hd : X.Nodup) (hv : ∀ i ∈ X, (p i).Valid) (ρ : α → Nat) :
    Pending X ρ p p (queue X ρ) := by
  refine ⟨⟨hv,fun _ _ _ hx => hx⟩,fun _ hi => List.mem_mergeSort.mp hi,
    (List.mergeSort_perm _ _).symm.nodup hd,?_,fun _ _ _ hj _ => List.mem_mergeSort.mpr hj,
    fun _ _ => rfl,fun _ hi hn => False.elim (hn (List.mem_mergeSort.mpr hi))⟩
  have hs := List.sorted_mergeSort (le:=fun i j => decide (ρ i ≤ ρ j))
    (by simp only [decide_eq_true_iff]; intros; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_iff]; intros; omega) X
  simpa only [queue,decide_eq_true_iff] using hs

theorem Pending.step (h : Pending X ρ p m (i::Y)) (ha : AffineOn X f) (d : β) :
    Pending X ρ p (stepSource f d m i) Y := by
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp h.simple
  obtain ⟨ho,ht⟩ := List.pairwise_cons.mp h.ordered
  refine ⟨h.narrows.trans (ha.step h.narrows.valid (h.inside i List.mem_cons_self) d).2,
    fun _ hj => h.inside _ (List.mem_cons_of_mem _ hj),hd,ht,?_,?_,?_⟩
  · intro j hj k hk hr
    rcases List.mem_cons.mp (h.later j (List.mem_cons_of_mem _ hj) k hk hr) with he|he
    · subst k; exact False.elim (Nat.not_le.mpr hr (ho j hj))
    exact he
  · intro j hj
    have ne : j≠i := fun he => hn (he ▸ hj)
    rw [stepSource,setSource,if_neg ne,h.fresh j (List.mem_cons_of_mem _ hj)]
  · intro j hj hj'
    by_cases he : j=i
    · rw [stepSource,setSource,if_pos he]
      exact ⟨_,rfl⟩
    rw [stepSource,setSource,if_neg he]
    exact h.fixed j hj (fun hc => hj' ((List.mem_cons.mp hc).resolve_left he))

structure Timely (X : List α) (ρ : α → Nat) (p : α → Law β) (after : Bool)
    (P : α → (α → β) → (α → Law β) → Rat) : Prop where
  affine : ∀ i ∈ X, ∀ s, Draw X p s → AffineOn X (P i s)
  known : ∀ i ∈ X, ∀ s t, Draw X p s → Draw X p t →
    (∀ j ∈ X, ρ j < ρ i ∨ (after=true ∧ j=i) → s j=t j) → P i s=P i t
  fresh : ∀ i ∈ X, ∀ s, Draw X p s → ∀ m,
    (∀ j ∈ X, ρ i < ρ j ∨ (after=false ∧ j=i) → m j=p j) → P i s m=P i s p
end ConstrainedForest.Law

import GreedyPort
/-! Nonnegative residual balances and maximality of the greedy packing. -/
set_option autoImplicit false
namespace ConstrainedForest.GreedyPort
open Law
variable {α β : Type} [DecidableEq α] {F : β → List α} {w : α → Rat} {L : List β}
    {X : List α} {x : α} {z : β} {k : Rat} {i : Outcome β}

theorem unspent (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y) (x : α) :
    0≤balance F w L x ∧ balance F w L x≤w x := by
  induction L generalizing w with
  | nil =>
    rw [balance,issue,mean,rs_nil]
    exact (show ∀ a : Rat,0≤a → 0≤a-0 ∧ a-0≤a by intros;grind) _ (hw x)
  | cons z zs ih =>
    rw [balance_cons]
    obtain ⟨hu,hv⟩ := ih (after_nn hw z) (fun _ he => hl _ (List.mem_cons_of_mem _ he))
    obtain ⟨a,_,ha⟩ := (offer_spec (w:=w) (hl z List.mem_cons_self)).1
    refine ⟨hu,Rat.le_trans hv ?_⟩
    rw [after,ha]
    exact (show ∀ a b : Rat,0≤b → a-b≤a by intros;grind) _
      _ (Rat.mul_nonneg (hw _) (ind_nonneg _))

theorem maximal (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y) :
    ∀ z ∈ L, ∃ x ∈ F z, balance F w L x=0 := by
  induction L generalizing w with
  | nil => simp
  | cons z zs ih =>
    have ht : ∀ y ∈ zs, ∃ x, x ∈ F y := fun _ he => hl _ (List.mem_cons_of_mem _ he)
    intro y hy
    simp only [balance_cons]
    rcases List.mem_cons.mp hy with rfl|hy
    · obtain ⟨a,ha,he⟩ := (offer_spec (w:=w) (hl y List.mem_cons_self)).1
      have hh := unspent (after_nn (F:=F) hw y) ht a
      have hg : after F w y a=0 := by
        simp only [after,he,uses,decide_eq_true ha,ind_true,Rat.mul_one]
        exact (show ∀ x : Rat, x-x=0 by intros;grind) _
      exact ⟨_,ha,Rat.le_antisymm (Rat.le_trans hh.2 (by rw [hg];exact Rat.le_refl)) hh.1⟩
    exact ih (after_nn hw z) ht _ hy

theorem spent (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y) (x : α) :
    (issue F w L).mean (uses F x) ≤ w x :=
  (show ∀ a b : Rat, 0≤a-b → b≤a by intros;grind) _ _ (unspent hw hl x).1

theorem exhausted (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y)
    (hd : X.Nodup) (hs : ∀ y ∈ L, (F y).length ≤ 4)
    (he : ∀ x ∈ X, ¬0<balance F w L x) :
    rs X w ≤ 4*(issue F w L).total := by
  have hu : rs X w ≤ rs X (fun x => (issue F w L).mean (uses F x)) := by
    exact rs_mono fun x hx =>
      (show ∀ a b : Rat, ¬0<a-b → a≤b by intros;grind) _ _ (he _ hx)
  apply Rat.le_trans hu
  simp only [mean,total]
  rw [rs_swap,←rs_smul]
  apply rs_mono
  intro i hi
  rw [rs_smul,Rat.mul_comm 4]
  apply Rat.mul_le_mul_of_nonneg_left _ ((issued hw hl).1 _ hi)
  unfold uses
  rw [rs_ind]
  have hb := nodup_size (ys:=F i.val) (hd.filter (fun a => decide (a ∈ F i.val)))
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans hb (hs _ ((issued hw hl).2 _ hi)))
end ConstrainedForest.GreedyPort

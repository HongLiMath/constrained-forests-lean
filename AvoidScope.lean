import SourceRanks
/-! Independent hits restricted to a subfamily of sources. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α}
    {p m e : α → Law β} {d : β} {ρ : α → Nat} {s t : α → β}
    {f g : (α → Law β) → Rat}


variable {P : α → β → Bool}

theorem miss_congr (he : ∀ i ∈ Y, m i=e i) (P : α → β → Bool) :
    miss Y P m=miss Y P e :=
  mult_congr fun i hi => by rw [he i hi]

theorem AffineOn.limited [DecidableEq α] (X : List α) (hd : Y.Nodup)
    (P : α → β → Bool) : AffineOn X (miss Y P) := by
  intro m hv i hi
  by_cases hy : i ∈ Y
  · exact miss_mean hd hy m P
  have he (x : β) : miss Y P (setSource m i x) = miss Y P m := by
    apply miss_congr
    intro j hj
    rw [setSource,if_neg (fun he : j=i => hy (he ▸ hj))]
  simp only [he,(hv _ hi).constant]

theorem fixed_miss (he : ∀ i ∈ Y, m i=pure (s i)) (P : α → β → Bool) :
    miss Y P m = ind (!(Y.any (fun i => P i (s i)))) := by
  have ht := miss_fixed he P
  cases hb : Y.any (fun i => P i (s i)) <;> rw [hb] at ht <;> simp only [ind] at * <;>
    simp only [Bool.not_false,Bool.not_true,if_false,if_true,Bool.false_eq_true] at * <;> grind

theorem miss_bounds (hv : ∀ i ∈ Y, (m i).Valid) (P : α → β → Bool) :
    0 ≤ miss Y P m ∧ miss Y P m ≤ 1 := by
  induction Y with
  | nil => exact ⟨show (0:Rat)≤1 by decide +kernel,Rat.le_refl⟩
  | cons i Y ih =>
    obtain ⟨hn,ho⟩ := ih (fun _ hj => hv _ (List.mem_cons_of_mem _ hj))
    have ha : 0 ≤ (m i).event (fun x => !P i x) :=
      (hv _ List.mem_cons_self).lower fun _ _ => ind_nonneg _
    have hb : (m i).event (fun x => !P i x) ≤ 1 :=
      (hv _ List.mem_cons_self).upper fun _ _ => ind_le _
    refine ⟨Rat.mul_nonneg ha hn,?_⟩
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ho ha) (by rw [Rat.mul_one];exact hb)
end ConstrainedForest.Law

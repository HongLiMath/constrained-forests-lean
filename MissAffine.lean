import IndependentHit
/-! Conditional miss probabilities are products. Each is affine in every unrevealed source. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α} {P : α → β → Bool}
    {m : α → Law β} {w : α → Rat} {U : List γ} {z : Rat}


theorem miss_fixed {u : α → β} (h : ∀ i ∈ X, m i=pure (u i)) (P : α → β → Bool) :
    1-miss X P m = ind (X.any (fun i => P i (u i))) := by
  have he : miss X P m=mult X (fun i => ind (!P i (u i))) := by
    apply mult_congr
    intro i hi
    rw [h _ hi,event,mean_pure]
  rw [he,mult_ind]
  have ht : X.all (fun i => !P i (u i))= !(X.any (fun i => P i (u i))) := by
    clear h he
    induction X with
    | nil => rfl
    | cons i X ih =>
      rw [List.all_cons,List.any_cons,ih,Bool.not_or]
  rw [ht]
  cases X.any (fun i => P i (u i)) <;> exact (by decide +kernel)

variable [DecidableEq α]
theorem miss_set (hd : X.Nodup) (hi : i ∈ X) (v : β) :
    miss X P (setSource m i v)=miss (FG.without X i) P m*ind (!P i v) := by
  rw [miss,mult_omit hd hi,show setSource m i v i=pure v from if_pos rfl,event,mean_pure]
  congr 1
  apply mult_congr
  intro j hj
  rw [setSource,if_neg (FG.mem_without.mp hj).2]

theorem miss_mean (hd : X.Nodup) (hi : i ∈ X) (m : α → Law β) (P : α → β → Bool) :
    (m i).mean (fun v => miss X P (setSource m i v))=miss X P m := by
  simp only [miss_set hd hi,mean_smul]
  unfold miss
  rw [mult_omit hd hi]
  rfl

theorem mean_set (hv : (m i).Valid) (j : α) (f : β → Rat) :
    (m i).mean (fun v => (setSource m i v j).mean f)=(m j).mean f := by
  by_cases he : j=i
  · simp [he,setSource]
  simp only [setSource,if_neg he,hv.constant]
end ConstrainedForest.Law

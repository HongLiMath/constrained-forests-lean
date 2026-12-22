import PrivateOffers
/-! An injective witness bound with no requirement that the resource list be duplicate free. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} {X : List α} {Y : List β} {w : α → Bool}

theorem unique_indicator (hd : X.Nodup)
    (he : ∀ i ∈ X, ∀ j ∈ X, w i=true → w j=true → i=j) :
    rs X (fun i => ind (w i)) ≤ 1 := by
  by_cases hh : ∃ i ∈ X, w i=true
  · obtain ⟨i,hi,ht⟩ := hh
    rw [rs_single hd hi]
    · exact ind_le _
    intro j hj hn
    rw [Bool.eq_false_iff.mpr (fun hz => hn (he _ hj _ hi hz ht)),ind_false]
  rw [rs_eq_zero (fun i hi => show ind (w i)=0 from if_neg (fun hx => hh ⟨i,hi,hx⟩))]
  decide +kernel

theorem witness_size (R : α → β → Prop) (hd : X.Nodup) (h : ∀ i ∈ X, ∃ j ∈ Y, R i j)
    (hu : ∀ i ∈ X, ∀ k ∈ X, ∀ j ∈ Y, R i j → R k j → i=k) :
    (X.length:Rat) ≤ (Y.length:Rat) := by
  classical
  let f := fun i j => ind (decide (R i j))
  have hl : rs X (fun _ => 1) ≤ rs X (fun i => rs Y (f i)) := by
    apply rs_mono
    intro i hi
    obtain ⟨j,hj,he⟩ := h _ hi
    have hx := rs_ge (f:=f i) (fun _ _ => ind_nonneg _) hj
    simpa only [f,decide_eq_true he,ind_true] using hx
  rw [rs_swap,rs_const,Rat.mul_one] at hl
  have hr := Rat.le_trans hl (rs_mono (g:=fun _ => 1) (fun j hj =>
    unique_indicator hd (fun i hi k hk he hf => hu i hi k hk j hj
      (of_decide_eq_true he) (of_decide_eq_true hf))))
  rw [rs_const,Rat.mul_one] at hr
  exact hr

theorem length_parts (X : List α) (p : α → Bool) :
    (X.length:Rat)=(X.filter p).length + ((X.filter fun i => !p i).length:Rat) := by
  have hh := rs_parts X p (fun _ => 1)
  simpa only [rs_const,Rat.mul_one] using hh
end ConstrainedForest

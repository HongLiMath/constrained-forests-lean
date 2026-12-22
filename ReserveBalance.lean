import Allotment
/-! Exact marginal accounting for every linear objective, including the rank and all induced-set constraints. -/
set_option autoImplicit false
namespace ConstrainedForest.Allocation
open Law
variable {α β : Type} {xs : List α} {r : α → Rat} {Y : List β} {p k t ρ : Rat}
    {F : β → α → Rat} {i : α} {b : β}

namespace Reserve
variable (h : Reserve xs r Y p k t ρ F)
include h

theorem balance (f : α → Rat) :
    p*rs Y (fun b => rs xs (fun i => F b i*f i)) +
      remainder Y p * rs xs (fun i => residual r Y p ρ F i*f i) =
    (1/ρ)*rs xs (fun i => r i * f i) := by
  rw [rs_swap Y xs (fun b i => F b i*f i)]
  simp only [rs_mul Y]
  rw [← rs_smul,←rs_smul,←rs_add,←rs_smul]
  apply rs_congr
  intro i _
  have := congrArg (· * f i) (h.row i)
  simpa only [debit,Rat.add_mul,Rat.mul_assoc] using this

theorem rank : rs xs (residual r Y p ρ F) = k-1 := by
  have ht := h.balance (fun _ => 1)
  simp only [Rat.mul_one] at ht
  rw [rs_congr h.total,rs_const,h.input,← Rat.mul_assoc (1/ρ),inv_right h.scale,Rat.one_mul] at ht
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ h.left <;>
    unfold remainder at * <;> grind

theorem inside_bound (f : α → Rat) (hf : Nonnegative xs f) {s : Rat}
    (he : rs xs (fun i => r i*f i) ≤ ρ*remainder Y p*s) :
    rs xs (fun i => residual r Y p ρ F i*f i) ≤ s := by
  have ht := h.balance f
  have hp := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt (inv_pos h.scale))
  rw [←Rat.mul_assoc,←Rat.mul_assoc,inv_right h.scale,Rat.one_mul] at hp
  have h1 : 0 ≤ p*rs Y (fun b => rs xs (fun i => F b i*f i)) :=
    Rat.mul_nonneg (Rat.le_of_lt h.price) (rs_nonneg fun b hb =>
      rs_nonneg fun i hi => Rat.mul_nonneg (h.capacity _ hb _ hi).1 (hf _ hi))
  apply Rat.le_of_mul_le_mul_left _ h.left
  grind

end Reserve
end ConstrainedForest.Allocation

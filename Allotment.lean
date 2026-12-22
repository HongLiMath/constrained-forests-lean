import Mixture
/-! Charge all requested marginals against the original capacities before normalizing the remainder. -/
set_option autoImplicit false
namespace ConstrainedForest.Allocation
open Law
variable {α β : Type} {xs : List α} {r : α → Rat} {Y : List β} {p k t ρ : Rat}
    {F : β → α → Rat} {i : α} {b : β}

def debit (Y : List β) (p : Rat) (F : β → α → Rat) (i : α) := p*rs Y (fun b => F b i)

def residual (r : α → Rat) (Y : List β) (p ρ : Rat) (F : β → α → Rat) (i : α) :=
  ((1/ρ)*r i-debit Y p F i)/remainder Y p

structure Reserve (xs : List α) (r : α → Rat) (Y : List β) (p k t ρ : Rat) (F : β → α → Rat) :
    Prop where
  nn : Nonnegative xs r
  price : 0 < p
  left : 0 < remainder Y p
  scale : 0 < ρ
  upper : ρ ≤ 2
  cutoff : 0 < t
  budget : 2*((Y.length:Rat)*p)*k ≤ t
  capacity : ∀ b ∈ Y, ∀ i ∈ xs, 0 ≤ F b i ∧ t * F b i ≤ k*r i
  total : ∀ b ∈ Y, rs xs (F b) = k-1
  input : rs xs r = ρ*(k-1)

namespace Reserve
variable (h : Reserve xs r Y p k t ρ F)
include h
theorem debit_nn (hi : i ∈ xs) : 0 ≤ debit Y p F i :=
  Rat.mul_nonneg (Rat.le_of_lt h.price) (rs_nonneg fun _ hb => (h.capacity _ hb _ hi).1)

theorem debit_bound (hi : i ∈ xs) : 2*debit Y p F i ≤ r i := by
  have ht : t*rs Y (fun b => F b i) ≤ (Y.length:Rat)*(k*r i) := by
    rw [←rs_smul,←rs_const]
    exact rs_mono fun _ hb => (h.capacity _ hb _ hi).2
  have hh := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt h.price)
  have he := Rat.mul_le_mul_of_nonneg_right h.budget (h.nn _ hi)
  apply Rat.le_of_mul_le_mul_left _ h.cutoff
  unfold debit
  grind

theorem available (hi : i ∈ xs) : debit Y p F i ≤ (1/ρ)*r i := by
  have hl := Rat.mul_le_mul_of_nonneg_right h.upper (h.debit_nn hi)
  apply Rat.le_of_mul_le_mul_right _ h.scale
  rw [Rat.mul_comm (1/ρ),Rat.mul_assoc,inv_right h.scale,Rat.mul_one,Rat.mul_comm]
  exact Rat.le_trans hl (h.debit_bound hi)

theorem row (i : α) : debit Y p F i + remainder Y p * residual r Y p ρ F i = (1/ρ)*r i := by
  rw [residual,Rat.mul_comm (remainder Y p),Rat.div_mul_cancel (Rat.ne_of_gt h.left)]
  grind

theorem feasible : Nonnegative xs (residual r Y p ρ F) := by
  intro i hi
  have h1 := h.row i
  have h2 := h.available hi
  apply Rat.le_of_mul_le_mul_left _ h.left
  rw [Rat.mul_zero]
  grind
end Reserve
end ConstrainedForest.Allocation

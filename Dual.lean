import History
/-! Finite dual charging, with nonnegative weights indexed by the allowed
edges. In particular the argument works without any use of LP duality. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

def pairCost {n : Nat} (x c : Fin n → Rat) := rs (List.finRange n) (fun e => x e*c e)

theorem pair_add {n : Nat} (x a b : Fin n → Rat) :
    pairCost x (fun e => a e+b e) = pairCost x a+pairCost x b := by
  unfold pairCost
  rw [← rs_add]
  apply rs_congr
  intro e _
  grind

theorem pair_mono {n : Nat} {x a b : Fin n → Rat} (hx : ∀ e, 0 ≤ x e)
    (h : ∀ e, 0 < x e → a e ≤ b e) : pairCost x a ≤ pairCost x b := by
  apply rs_mono_fin
  intro e
  have he := hx e
  by_cases hp : 0 < x e
  · exact Rat.mul_le_mul_of_nonneg_left (h e hp) he
  · have h0 : x e = 0 := by grind
    rw [h0,Rat.zero_mul,Rat.zero_mul]; exact Rat.le_refl

theorem pair_swap {n : Nat} (x c : Fin n → Rat) : pairCost x c = pairCost c x :=
  rs_congr fun _ _ => Rat.mul_comm _ _

namespace Instance
variable (I : Instance)

theorem pair_weight (x : I.Point) : pairCost x I.price = I.weight x := pair_swap _ _
def priceOf (F : I.Edges) (c : I.Point) : Rat := pairCost (I.integral F) c

theorem price_actual (F : I.Edges) : I.priceOf F I.price = I.cost F :=
  (I.cost_sum F).symm

theorem price_subset {F H : I.Edges} (c : I.Point) (hc : ∀ e, H e = true → 0 ≤ c e)
    (h : sub F H) : I.priceOf F c ≤ I.priceOf H c := by
  apply rs_mono_fin
  intro e
  unfold integral
  cases he : H e with
  | true =>
    rw [← he]
    exact Rat.mul_le_mul_of_nonneg_right (ind_mono (h e)) (hc e he)
  | false =>
    have h0 : F e = false := by have := h e; cases hf : F e <;> grind
    rw [h0]
    exact Rat.le_refl

theorem price_union {M F H : I.Edges} {c : I.Point} (hc : ∀ e, M e = true → 0 ≤ c e)
    (hf : sub F M) : I.priceOf (cup F H) c ≤ I.priceOf F c + I.priceOf H c := by
  unfold priceOf pairCost
  rw [← rs_add]
  apply rs_mono_fin
  intro e
  unfold integral cup
  cases h : F e with
  | false => simp; exact Rat.le_refl
  | true =>
    have := hc e (hf e h)
    cases H e <;> simp <;> grind

theorem capY_integral (F : I.Edges) (S : I.Cut) :
    I.capY (I.integral F) S = I.degree F S := I.capY_sum _ _

theorem rate_charge (B : I.Partition) (x : I.Point) :
    pairCost x (I.rate B) =
      rs (List.finRange I.n) (fun v => ind (I.act B v)*I.capY x (B.fiber v)) := by
  unfold pairCost rate
  simp only [← rs_smul]
  rw [rs_swap (f:=fun e v => x e*(ind (I.act B v)*ind (I.cutBit (B.fiber v) e)))]
  apply rs_congr
  intro v _
  rw [I.capY_sum,← rs_smul]
  apply rs_congr
  intro e _
  grind

theorem load_charge (qs : I.History) (x : I.Point) :
    pairCost x (I.load qs) = rs qs (fun q => q.dt * pairCost x (I.rate q.partition)) := by
  unfold pairCost load
  simp only [← rs_smul]
  rw [rs_swap (f:=fun e (q : I.Event) => x e*q.load e)]
  apply rs_congr
  intro q _
  apply rs_congr
  intro e _
  unfold Event.load
  grind

def Fractional (x : I.Point) : Prop := ∀ S, I.f S = true → 1 ≤ I.capY x S

theorem integral_feasible {F : I.Edges} (hf : I.feasible F) : I.Fractional (I.integral F) := by
  intro S hs
  rw [I.capY_integral]
  exact I.degree_ge_one hf hs

theorem charge_fractional {x : I.Point} (hf : I.Fractional x) (B : I.Partition) :
    I.count B ≤ pairCost x (I.rate B) := by
  rw [I.rate_charge]
  apply rs_mono_fin
  intro v
  cases ha : I.act B v with
  | false => simp; exact Rat.le_refl
  | true => rw [ind_true,Rat.one_mul]; exact hf _ ha

namespace Grows
variable {I : Instance} {M : I.Edges} {s t : I.EventState} {qs : I.History}
variable (h : I.Grows M s qs t)
include h

theorem weighted_load {x : I.Point} (hx : ∀ e, 0 ≤ x e)
    (hs : ∀ e, 0 < x e → M e = true) : pairCost x (I.load qs) ≤ pairCost x s.d :=
  pair_mono hx (fun e he => h.load_le e (hs e he))

theorem dual {x : I.Point} (hx : ∀ e, 0 ≤ x e) (hs : ∀ e, 0 < x e → M e = true)
    (hf : I.Fractional x) : I.growth qs ≤ pairCost x s.d := by
  apply Rat.le_trans _ (h.weighted_load hx hs)
  rw [I.load_charge]
  apply rs_mono
  intro q hq
  exact Rat.mul_le_mul_of_nonneg_left (I.charge_fractional hf _) (h.event_props hq).1

theorem dual_integral {F : I.Edges} (hf : I.feasible F) (hs : sub F M) :
    I.growth qs ≤ I.priceOf F s.d := by
  refine h.dual (fun e => ind_nonneg (F e)) ?_ (I.integral_feasible hf)
  intro e he
  cases hx : F e with
  | true => exact hs e hx
  | false => change 0 < ind (F e) at he; rw [hx,ind_false] at he; grind

theorem price_load (F : I.Edges) :
    I.priceOf F s.d = I.priceOf F t.d +
      rs qs (fun q => q.dt * (I.compressed q.partition).activeDegree F (I.act q.partition)) := by
  unfold priceOf
  have he : s.d = fun e => t.d e + I.load qs e := funext h.residual
  rw [he,pair_add,I.load_charge]
  apply congrArg (fun v => pairCost (I.integral F) t.d + v)
  apply rs_congr
  intro q _
  rw [← I.rate_sum]
  rfl

end Grows
end Instance
end ConstrainedForest

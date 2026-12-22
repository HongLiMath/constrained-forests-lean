import OrderPrefixes
/-! Truncate nonnegative capacities from the front, splitting at most the last retained occurrence. -/
set_option autoImplicit false
namespace ConstrainedForest.PrefixLaw
open Kruskal
variable {α β : Type} {xs ys : List α} {V : List β} {p : β → α → Bool}
    {f w : α → Rat} {a b c x y z : Rat} {u : α} {q r : β} {m : Law α}

def takeMass (w : α → Rat) : List α → Rat → Law α
  | [],_ => []
  | u::xs,c =>
    let k := least c (w u)
    ⟨k,u⟩ :: takeMass w xs (c-k)

theorem take_len (w : α → Rat) (xs : List α) (c : Rat) : (takeMass w xs c).length=xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons u xs ih => rw [takeMass,List.length_cons,ih,List.length_cons]

theorem residual (c x : Rat) : 0 ≤ c-least c x :=
  (show ∀ c a : Rat, a ≤ c → 0 ≤ c-a by intros;grind) _ _ (least_left _ _)

theorem take_support (hn : Nonnegative xs w) (hc : 0 ≤ c) {i : Outcome α}
    (hi : i ∈ takeMass w xs c) : i.val ∈ xs ∧ 0 ≤ i.prob := by
  induction xs generalizing c with
  | nil => contradiction
  | cons u xs ih =>
    rw [takeMass] at hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨List.mem_cons_self,least_bound hc (hn u (by simp))⟩
    obtain ⟨he,hp⟩ := ih (fun v hv => hn v (by simp [hv])) (residual _ _) hi
    exact ⟨List.mem_cons_of_mem _ he,hp⟩

theorem take_cost (hn : Nonnegative xs w) (hf : Nonnegative xs f) (c : Rat) :
    (takeMass w xs c).mean f ≤ rs xs (fun u => w u*f u) := by
  induction xs generalizing c with
  | nil => exact Rat.le_refl
  | cons u xs ih =>
    rw [takeMass,Law.mean,rs_cons,rs_cons]
    exact price_add (Rat.mul_le_mul_of_nonneg_right (least_right _ _) (hf _ (by simp)))
      (ih (fun _ h => hn _ (by simp [h])) (fun _ h => hf _ (by simp [h])) _)

theorem take_step (hy : 0 ≤ y) :
    least c x + least (c-least c x) y=least c (x+y) := by
  unfold least
  split <;> split <;> split <;> apply Rat.le_antisymm <;> grind

theorem take_prefix {P : α → Bool} (hn : Nonnegative xs w) (hp : Initial xs P) (hc : 0 ≤ c) :
    (takeMass w xs c).event P=least c (rs xs (fun u => w u*ind (P u))) := by
  induction xs generalizing c with
  | nil =>
    exact (Rat.le_antisymm (least_right c 0) (least_bound hc Rat.le_refl)).symm
  | cons u xs ih =>
    have ht : Nonnegative xs w := fun v hv => hn v (by simp [hv])
    obtain ⟨hh,he⟩ := List.pairwise_cons.mp hp
    rw [takeMass,Law.event,Law.mean,rs_cons,rs_cons]
    change least c (w u)*ind (P u)+(takeMass w xs (c-least c (w u))).event P=_
    rw [ih ht he (residual _ _)]
    cases hu : P u with
    | true =>
      rw [ind_true,Rat.mul_one,Rat.mul_one]
      exact take_step (rs_nonneg fun v hv => Rat.mul_nonneg (ht _ hv) (ind_nonneg _))
    | false =>
      have hz (v : α) (hv : v ∈ xs) : w v*ind (P v)=0 := by
        rw [Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (hu.symm.trans (hh v hv h))),
          ind_false,Rat.mul_zero]
      have h0 : ∀ a : Rat, 0 ≤ a → least a 0=0 := fun a ha =>
        Rat.le_antisymm (least_right a 0) (least_bound ha Rat.le_refl)
      rw [rs_eq_zero hz,ind_false,Rat.mul_zero,Rat.mul_zero,Rat.zero_add,Rat.zero_add,
        h0 _ (residual _ _),h0 _ hc]
end ConstrainedForest.PrefixLaw

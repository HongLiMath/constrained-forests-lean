import BuyBudget
/-! A quadratic lower bound for a union of independent events, using only lower bounds on its marginals. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α} {P : α → β → Bool}
    {m : α → Law β} {w : α → Rat} {U : List γ} {z : Rat}


def miss (X : List α) (P : α → β → Bool) (m : α → Law β) :=
  mult X (fun i => (m i).event fun v => !P i v)

theorem Valid.complement {l : Law β} (h : l.Valid) (p : β → Bool) :
    l.event (fun v => !p v)=1-l.event p := by
  have he : (fun v => ind (!p v))=(fun v => (1:Rat)-ind (p v)) := by
    funext v;cases p v <;> exact (by decide +kernel)
  rw [event,he,mean_sub,h.constant]
  rfl

theorem hit_step (u x s t : Rat) (hu : x ≤ u) (hx : 0 ≤ x) (hv : u ≤ 1) (hs : s ≤ 1) (hn : 0 ≤ s)
    (ht : 2*s-s*s ≤ 2*(1-t)) :
    2*(x+s)-(x+s)*(x+s) ≤ 2*(1-(1-u)*t) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-u by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ u-x by grind) (show 0 ≤ 1-s by grind)
  have h3 := Rat.mul_nonneg hx hx
  have h4 := Rat.mul_nonneg (Rat.le_trans hx hu) (Rat.mul_nonneg hn hn)
  grind

theorem union_quadratic (hv : ∀ i ∈ X, (m i).Valid)
    (hn : Nonnegative X w) (hw : ∀ i ∈ X, w i ≤ (m i).event (P i)) (hu : rs X w ≤ 1) :
    2*rs X w-rs X w*rs X w ≤ 2*(1-miss X P m) := by
  induction X with
  | nil => exact (by decide +kernel : (2:Rat)*0-0*0 ≤ 2*(1-1))
  | cons i X ih =>
    have hi := hv i List.mem_cons_self
    have hn' := hn i List.mem_cons_self
    rw [rs_cons] at hu
    have ht := ih (fun _ h => hv _ (List.mem_cons_of_mem _ h))
      (fun _ h => hn _ (List.mem_cons_of_mem _ h)) (fun _ h => hw _ (List.mem_cons_of_mem _ h))
      ((show ∀ a b : Rat, 0 ≤ a → a+b ≤ 1 → b ≤ 1 by intros;grind) _ _ hn' hu)
    rw [rs_cons,miss,mult,hi.complement]
    exact hit_step _ _ _ _ (hw i List.mem_cons_self) hn' (hi.upper (fun _ _ => ind_le _))
      ((show ∀ a b : Rat, 0 ≤ a → a+b ≤ 1 → b ≤ 1 by intros;grind) _ _ hn' hu)
      (rs_nonneg (fun j hj => hn j (List.mem_cons_of_mem _ hj))) ht

theorem union_lower (hv : ∀ i ∈ X, (m i).Valid)
    (hn : Nonnegative X w) (hw : ∀ i ∈ X, w i ≤ (m i).event (P i)) (hu : rs X w ≤ 1/32) :
    63*rs X w ≤ 64*(1-miss X P m) := by
  have hh := union_quadratic hv hn hw (Rat.le_trans hu (by decide +kernel))
  have hz := Rat.mul_le_mul_of_nonneg_left hu (show (0:Rat) ≤ 32 by decide +kernel)
  rw [show (32:Rat)*(1/32)=1 by decide +kernel] at hz
  have hr := Rat.mul_le_mul_of_nonneg_left hz (rs_nonneg hn)
  rw [Rat.mul_one] at hr
  exact (show ∀ s p : Rat, 2*s-s*s ≤ 2*(1-p) → s*(32*s) ≤ s →
    63*s ≤ 64*(1-p) by intros;grind) _ _ hh hr
#print axioms union_lower
end ConstrainedForest.Law

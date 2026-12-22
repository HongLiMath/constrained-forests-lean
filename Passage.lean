import Hues
/-! A chain with two crossings of a distinguished set. The terminal
comparison uses a signed potential, so the same proof handles every
linear functional in the unit ball of the dual of the one-norm. -/
set_option autoImplicit false
namespace ConstrainedForest.Paint

variable {α δ : Type}
inductive Route (x y : δ → α) : α → List δ → α → Prop
  | nil (a : α) : Route x y a [] a
  | cons (e : δ) {es : List δ} {b : α} (h : Route x y (y e) es b) :
      Route x y (x e) (e::es) b

namespace Route
variable {x y : δ → α} {es fs : List δ} {a b c : α}
theorem append (h : Route x y a es b) (k : Route x y b fs c) : Route x y a (es ++ fs) c := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

def debt (s : Prop) (k t f : Rat) :=
  (k=0 ∧ ¬s ∧ t ≤ -f) ∨ (k=1 ∧ s ∧ t ≤ 0) ∨ (k=2 ∧ ¬s ∧ t ≤ f) ∨ 2 < k

theorem same {s r : Prop} {k t a b p : Rat}
    (hd : debt r k t b) (hs : s ↔ r) (h : p ≤ 0) (h1 : p+b ≤ a) (h2 : p+a ≤ b) :
    debt s k (p+t) a := by
  unfold debt at *
  grind

theorem swap {s r : Prop} {k t a b p : Rat}
    (hd : debt r k t b) (hs : (s ∧ ¬r) ∨ (¬s ∧ r))
    (h1 : s → p ≤ b) (h2 : r → p ≤ a) :
    debt s (1+k) (p+t) a := by
  unfold debt at *
  rcases hd with h|h|h|h <;> grind

structure Balance (s r : Prop) (a b p : Rat) (u : Bool) : Prop where
  quiet : u = false → (s ↔ r) ∧ p ≤ 0 ∧ p+b ≤ a ∧ p+a ≤ b
  cross : u = true → ((s ∧ ¬r) ∨ (¬s ∧ r)) ∧ (s → p ≤ b) ∧ (r → p ≤ a)

theorem suffix (h : Route x y a es b) {S : α → Prop} {f : α → Rat}
    {u : δ → Bool} {p : δ → Rat} (hb : ¬S b)
    (ht : ∀ e ∈ es, Balance (S (x e)) (S (y e)) (f (x e)) (f (y e)) (p e) (u e)) :
    debt (S a) (rs es (fun e => ind (u e))) (rs es p - f b) (f a) := by
  induction h with
  | nil =>
    rw [rs_nil,rs_nil]
    exact Or.inl ⟨rfl,hb,by grind⟩
  | @cons e es b _ ih =>
    have hd := ih hb (fun i hi => ht i (List.mem_cons_of_mem e hi))
    have he := ht e List.mem_cons_self
    rw [rs_cons,rs_cons,show p e + rs es p - f b = p e+(rs es p-f b) by grind]
    cases hu : u e with
    | false =>
      obtain ⟨hs,h0,h1,h2⟩ := he.quiet hu
      rw [ind_false,Rat.zero_add]
      exact same hd hs h0 h1 h2
    | true =>
      obtain ⟨hs,h1,h2⟩ := he.cross hu
      exact swap hd hs h1 h2

theorem two (h : Route x y a es b) {S : α → Prop} {f : α → Rat}
    {u : δ → Bool} {p : δ → Rat} (hb : ¬S b)
    (ht : ∀ e ∈ es, Balance (S (x e)) (S (y e)) (f (x e)) (f (y e)) (p e) (u e))
    (hc : rs es (fun e => ind (u e)) = 2) : rs es p ≤ f a + f b := by
  have hh := h.suffix hb ht
  rw [hc,debt] at hh
  grind
end Route
end ConstrainedForest.Paint

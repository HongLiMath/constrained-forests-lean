import Passage
/-! A signed path estimate for a region entered and left once. -/
set_option autoImplicit false
namespace ConstrainedForest.Paint
variable {α β δ : Type} [DecidableEq β] {w : β → β → Rat}

namespace Test
variable (h : Test w)
include h
theorem balance {s r : Prop} {u : Bool} {a b c d : β} {z : Rat}
    (hs : u = true ↔ (s ∧ ¬r) ∨ (¬s ∧ r))
    (hl : s → a = c) (hr : r → b = d)
    (ht : u = false → ink a b ≤ z) (hf : ink c d ≤ z) :
    Route.Balance s r (w a c) (w b d) (w a b-5*z) u := by
  have hn := Rat.le_trans (ink_nn _ _) hf
  constructor
  · intro hu
    have he : s ↔ r := by grind
    have hc := ht hu
    have hp := h.bound a b
    have h1 := h.both a c b d
    have h2 := h.both b d a c
    rw [ink_comm b a,ink_comm d c] at h2
    exact ⟨he,by grind,by grind,by grind⟩
  · intro hu
    refine ⟨hs.mp hu,?_,?_⟩
    · intro hi
      rw [hl hi,h.symm c b]
      have hm := h.move c d b
      rw [h.symm c b,h.symm d b] at hm
      grind
    · intro hi
      rw [hr hi]
      have hm := h.move d c a
      rw [h.symm d a,h.symm c a,ink_comm d c] at hm
      grind

theorem excursion {x y : δ → α} {a b : α} {es : List δ}
    (hr : Route x y a es b) (C F : α → β)
    {S : α → Prop} {u : δ → Bool} {D : δ → Rat}
    (hb : ¬S b) (hs : ∀ e ∈ es, u e = true ↔
      (S (x e) ∧ ¬S (y e)) ∨ (¬S (x e) ∧ S (y e)))
    (hi : ∀ v, S v → C v = F v)
    (ht : ∀ e ∈ es, u e = false → ink (C (x e)) (C (y e)) ≤ D e)
    (hf : ∀ e ∈ es, ink (F (x e)) (F (y e)) ≤ D e)
    (hc : rs es (fun e => ind (u e)) = 2) :
    rs es (fun e => w (C (x e)) (C (y e))) ≤ w (C a) (F a) + w (C b) (F b) + 5*rs es D := by
  have hh := hr.two (f:=fun v => w (C v) (F v))
    (p:=fun e => w (C (x e)) (C (y e))-5*D e) hb
    (fun e he => h.balance (hs e he) (hi _) (hi _) (ht e he) (hf e he)) hc
  rw [rs_sub,rs_smul] at hh
  grind
end Test
omit [DecidableEq β] in
theorem Route.series {x y : δ → α} {a b : α} {es : List δ}
    (hr : Route x y a es b) (C : α → β) (h : Charge w) :
    w (C a) (C b) ≤ rs es (fun e => w (C (x e)) (C (y e))) := by
  induction hr with
  | nil => rw [h.diag,rs_nil]; exact Rat.le_refl
  | cons e _ ih => exact Rat.le_trans (h.tri _ (C (y e)) _) (Rat.add_le_add_left.mpr ih)
end ConstrainedForest.Paint

import Tracker
/-! Color transitions, with symmetric signed test functions of norm at
most one. The choice of the test is independent of the chosen coloring. -/
set_option autoImplicit false
namespace ConstrainedForest.Paint
variable {α β : Type} [DecidableEq β] {a b c : β}

def ink (a b : β) := ind (decide (a ≠ b))
@[simp] theorem ink_same (a : β) : ink a a = 0 := by simp [ink]
theorem ink_one (h : a ≠ b) : ink a b = 1 := by simp [ink,h]
theorem ink_nn (a b : β) : 0 ≤ ink a b := ind_nonneg _
theorem ink_le (a b : β) : ink a b ≤ 1 := ind_le _
theorem ink_comm (a b : β) : ink a b = ink b a := by
  by_cases h : a = b
  · subst b; rfl
  · rw [ink_one h,ink_one (Ne.symm h)]
theorem ink_tri (a b c : β) : ink a c ≤ ink a b + ink b c := by
  by_cases h : a = b
  · rw [h,ink_same,Rat.zero_add]; exact Rat.le_refl
  rw [ink_one h]
  have := ink_le a c
  have := ink_nn b c
  grind

def line (F : α → β) (e : Leg α) := ink (F e.x) (F e.y)
def changes (G : List (Leg α)) (F : α → β) := rs G (line F)
theorem changes_nn (G : List (Leg α)) (F : α → β) : 0 ≤ changes G F :=
  rs_nonneg (fun _ _ => ink_nn _ _)
theorem changes_scale (k : Rat) (G : List (Leg α)) (F : α → β) :
    changes (inflate k G) F = changes G F := by rw [changes,changes,inflate,rs_map]; rfl
theorem changes_add (G H : List (Leg α)) (F : α → β) :
    changes (G ++ H) F = changes G F + changes H F := rs_append _ _ _
theorem changes_const (G : List (Leg α)) (b : β) :
    changes G (fun _ => b) = 0 := rs_eq_zero (fun _ _ => ink_same _)
theorem along {R : Leg α → Prop} {x y : α} {G : List (Leg α)}
    (h : Walk R x G y) (F : α → β) : ink (F x) (F y) ≤ changes G F := by
  induction h with
  | nil => rw [ink_same]; exact Rat.le_refl
  | @cons e es z _ _ ih =>
    exact Rat.le_trans (ink_tri _ (F e.y) _) (Rat.add_le_add_left.mpr ih)

structure Test (w : β → β → Rat) : Prop where
  diag : ∀ a, w a a = 0
  symm : ∀ a b, w a b = w b a
  top : ∀ a b, w a b ≤ 1
  low : ∀ a b, -1 ≤ w a b
structure Charge (w : β → β → Rat) : Prop extends Test w where
  nn : ∀ a b, 0 ≤ w a b
  tri : ∀ a b c, w a c ≤ w a b+w b c
theorem plain (β : Type) [DecidableEq β] : Charge (ink (β:=β)) :=
  ⟨⟨ink_same,ink_comm,ink_le,fun _ _ => Rat.le_trans (by decide +kernel) (ink_nn _ _)⟩,
    ink_nn,ink_tri⟩

namespace Test
variable {w : β → β → Rat} (h : Test w)
include h
theorem bound (a b : β) : w a b ≤ ink a b := by
  by_cases ht : a = b
  · rw [ht,ink_same,h.diag]; exact Rat.le_refl
  · rw [ink_one ht]; exact h.top _ _
theorem move (a b c : β) : w a c ≤ w b c + 2*ink a b := by
  by_cases ht : a = b
  · rw [ht,ink_same,Rat.mul_zero,Rat.add_zero]; exact Rat.le_refl
  · rw [ink_one ht]
    have := h.top a c
    have := h.low b c
    grind
theorem both (a b c d : β) : w a b ≤ w c d + 2*(ink a c + ink b d) := by
  have ht := h.move a c b
  have hu := h.move b d c
  rw [h.symm b c,h.symm d c] at hu
  grind
end Test
end ConstrainedForest.Paint

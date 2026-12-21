import Sums
/-! Exact one-dimensional parametric search. No real-number limits
or numerical approximation are used. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ConstrainedForest
def box (z : Rat) : Rat := if z ≤ 0 then 0 else if 1 ≤ z then 1 else z

theorem box_bounds (z : Rat) : 0 ≤ box z ∧ box z ≤ 1 := by
  unfold box
  split <;> try split
  all_goals grind

theorem box_zero {z : Rat} (h : z ≤ 0) : box z = 0 := by simp [box,h]
theorem box_one {z : Rat} (h : 1 ≤ z) : box z = 1 := by
  unfold box
  split <;> grind
theorem box_self {z : Rat} (hl : 0 ≤ z) (hu : z ≤ 1) : box z = z := by
  unfold box
  split <;> try split
  all_goals grind

def blend (x y a : Rat) := (1-a)*x + a*y

theorem blend_between {x y a : Rat} (ha : 0 ≤ a) (ha' : a ≤ 1) (h : x ≤ y) :
    x ≤ blend x y a ∧ blend x y a ≤ y := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h ha
  have h2 := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-a by grind)
  unfold blend
  grind

theorem blend_affine (z c x y a : Rat) :
    z-blend x y a*c = blend (z-x*c) (z-y*c) a := by unfold blend; grind

theorem blend_exact {b x y : Rat} (h₁ : b < x) (h₂ : y ≤ b) :
    let a := (x-b)/(x-y)
    0 ≤ a ∧ a ≤ 1 ∧ blend x y a = b := by
  have h : 0 < x-y := by grind
  have he : (x-b)/(x-y)*(x-y) = x-b := Rat.div_mul_cancel (by grind)
  dsimp only
  refine ⟨Rat.le_of_mul_le_mul_right (by grind) h,
    Rat.le_of_mul_le_mul_right (by grind) h,?_⟩
  unfold blend
  grind

def outside (l r t : Rat) : Prop := t ≤ l ∨ r ≤ t

theorem no_break {l r t c z : Rat} (hc : 0 ≤ c)
    (h : outside l r ((z-t)/c)) : z-l*c ≤ t ∨ t ≤ z-r*c := by
  by_cases hp : 0 < c
  · have he : (z-t)/c*c = z-t := Rat.div_mul_cancel (by grind)
    rcases h with h | h
    · have := Rat.mul_le_mul_of_nonneg_right h hc
      left; grind
    · have := Rat.mul_le_mul_of_nonneg_right h hc
      right; grind
  · have hz : c = 0 := by grind
    rw [hz,Rat.mul_zero,Rat.mul_zero]
    exact Rat.le_total

/-- On a bracket containing no strict interior breakpoint every clipped
coordinate is affine, including coordinates of zero price. -/
theorem blend_box {l r a z c : Rat} (hc : 0 ≤ c) (hlr : l ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (lo : outside l r ((z-0)/c)) (hi : outside l r ((z-1)/c)) :
    box (z-blend l r a*c) = blend (box (z-l*c)) (box (z-r*c)) a := by
  obtain ⟨h1,h2⟩ := blend_between ha ha' hlr
  have hl := Rat.mul_le_mul_of_nonneg_right h1 hc
  have hr := Rat.mul_le_mul_of_nonneg_right h2 hc
  rcases no_break hc lo with h | h
  · rw [box_zero h,box_zero (show z-r*c ≤ 0 by grind),
        box_zero (show z-blend l r a*c ≤ 0 by grind)]
    unfold blend
    grind
  rcases no_break hc hi with k | k
  · rw [box_self (show 0 ≤ z-l*c by grind) k,
        box_self h (show z-r*c ≤ 1 by grind),
        box_self (show 0 ≤ z-blend l r a*c by grind) (by grind), blend_affine]
  · rw [box_one k,box_one (show 1 ≤ z-l*c by grind),
        box_one (show 1 ≤ z-blend l r a*c by grind)]
    unfold blend
    grind

/-- The search only compares two rational values at each breakpoint.
It does not need monotonicity outside the current bracket. -/
def narrow (f : Rat → Rat) (b : Rat) : List Rat → Rat → Rat → Rat × Rat
  | [], l, r => (l,r)
  | t :: ts, l, r =>
    if l < t ∧ t < r then
      if b < f t then narrow f b ts t r else narrow f b ts l t
    else narrow f b ts l r

structure Bracket (f : Rat → Rat) (b l r : Rat) (ts : List Rat) (w : Rat × Rat) : Prop where
  left : l ≤ w.1
  right : w.2 ≤ r
  ordered : w.1 ≤ w.2
  above : b < f w.1
  below : f w.2 ≤ b
  clear : ∀ t ∈ ts, outside w.1 w.2 t

theorem narrow_spec {f : Rat → Rat} {b l r : Rat} (ts : List Rat)
    (hlr : l ≤ r) (hl : b < f l) (hr : f r ≤ b) : Bracket f b l r ts (narrow f b ts l r) := by
  induction ts generalizing l r with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl,hlr,hl,hr,by simp⟩
  | cons t ts ih =>
    rw [narrow]
    split
    next h =>
      split
      next hx =>
        have z := ih (l:=t) (r:=r) (by grind) hx hr
        refine ⟨Rat.le_trans (Rat.le_of_lt h.1) z.left,z.right,z.ordered,z.above,z.below,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · subst u; exact Or.inl z.left
        · exact z.clear u hu
      next hx =>
        have z := ih (l:=l) (r:=t) (by grind) hl (by grind)
        refine ⟨z.left,Rat.le_trans z.right (Rat.le_of_lt h.2),z.ordered,z.above,z.below,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · subst u; exact Or.inr z.right
        · exact z.clear u hu
    next h =>
      have z := ih hlr hl hr
      refine ⟨z.left,z.right,z.ordered,z.above,z.below,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with hu | hu
      · subst u
        have := z.left
        have := z.right
        unfold outside
        grind
      · exact z.clear u hu

def topValue : List Rat → Rat
  | [] => 0
  | x::xs => if topValue xs ≤ x then x else topValue xs

theorem top_spec (xs : List Rat) : 0 ≤ topValue xs ∧ ∀ t ∈ xs, t ≤ topValue xs := by
  induction xs with
  | nil => exact ⟨Rat.le_refl,by simp⟩
  | cons x xs ih =>
    rw [topValue]
    have hz := ih.1
    constructor
    · split <;> grind
    · intro t ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst t; split <;> grind
      · have := ih.2 t ht
        split <;> grind

theorem sq_nonneg (a : Rat) : 0 ≤ a*a := by
  rcases (Rat.le_total : 0 ≤ a ∨ a ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have hx : 0 ≤ -a := by grind
    have := Rat.mul_nonneg hx hx
    grind

theorem box_distance {z u d : Rat} (h : 0 ≤ u) (h' : u ≤ 1) :
    let p := box (z-d)
    (p-u)*(p-u) ≤ (z-u)*(z-u) + 2*d*(u-p) := by
  let p := box (z-d)
  have hp : 0 ≤ (z-d-p)*(p-u) := by
    unfold p box
    split
    next h0 =>
      have := Rat.mul_nonneg (show 0 ≤ -(z-d) by grind) h
      grind
    next h0 =>
      split
      next h1 =>
        exact Rat.mul_nonneg (by grind) (by grind)
      next => grind
  have hsq := sq_nonneg (z-p)
  change (p-u)*(p-u) ≤ (z-u)*(z-u) + 2*d*(u-p)
  grind
end ConstrainedForest

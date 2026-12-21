import Subdivide
/-! Uniform comparison of two affine functions on a closed rational
subinterval. All subdivisions and inverse images are computed explicitly. -/
set_option autoImplicit false
namespace ConstrainedForest.Piecewise

structure Line where
  m : Rat
  b : Rat
def Line.val (f : Line) (x : Rat) := f.m*x + f.b
def Line.flat (k : Rat) : Line := ⟨0,k⟩
def Line.cross (f g : Line) := (g.b-f.b)/(f.m-g.m)
def Line.root (f : Line) (k : Rat) := (k-f.b)/f.m
@[simp] theorem Line.flat_val (k t : Rat) : (Line.flat k).val t = k := by
  simp [Line.val,Line.flat]

variable {i : Leg Rat} {s t x y : Rat} {a b : Line}
def On (i : Leg Rat) (x : Rat) := i.x ≤ x ∧ x ≤ i.y
def Below (i : Leg Rat) (a b : Line) : Prop := ∀ t, On i t → a.val t ≤ b.val t

theorem compare_aux {m x y u v z : Rat} (he : x*z+u = y*z+v) (hm : m = x-y)
    (hp : 0 ≤ m) (ht : t ≤ z) : x*t+u ≤ y*t+v := by
  have := Rat.mul_le_mul_of_nonneg_left ht hp
  subst m; grind

theorem Line.order_at (he : a.val x = b.val x) (hm : b.m ≤ a.m) (hx : avoids i.x i.y x) :
    Below i a b ∨ Below i b a := by
  have hp : 0 ≤ a.m-b.m := by grind
  rcases hx with h|h
  · right
    intro t ht
    have hu := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h ht.1) hp
    unfold val at he ⊢
    grind
  · left
    intro t ht
    exact compare_aux he rfl hp (Rat.le_trans ht.2 h)

theorem Line.cross_eq (hne : a.m ≠ b.m) :
    a.val (a.cross b) = b.val (a.cross b) := by
  have hn : a.m - b.m ≠ 0 := by intro he; apply hne; grind
  have he : a.cross b * (a.m-b.m) = b.b-a.b := Rat.div_mul_cancel hn
  unfold val
  grind

theorem Line.compare (hc : avoids i.x i.y (a.cross b)) :
    Below i a b ∨ Below i b a := by
  by_cases hn : a.m = b.m
  · by_cases hl : a.b ≤ b.b
    · left; intro t _; unfold val; rw [hn]; exact Rat.add_le_add_left.mpr hl
    · right; intro t _; unfold val; rw [hn]; exact Rat.add_le_add_left.mpr (Rat.le_of_lt (Rat.not_le.mp hl))
  · have he := Line.cross_eq hn
    by_cases hl : b.m ≤ a.m
    · exact Line.order_at he hl hc
    · exact (Line.order_at he.symm (Rat.le_of_lt (Rat.not_le.mp hl)) hc).symm

theorem Line.between (a : Line) (hx : On i x) :
    (a.val i.x ≤ a.val x ∧ a.val x ≤ a.val i.y) ∨
    (a.val i.y ≤ a.val x ∧ a.val x ≤ a.val i.x) := by
  by_cases hm : 0 ≤ a.m
  · left
    exact ⟨Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left hx.1 hm),
      Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left hx.2 hm)⟩
  · right
    have hn : 0 ≤ -a.m := by grind
    have := Rat.mul_le_mul_of_nonneg_left hx.1 hn
    have := Rat.mul_le_mul_of_nonneg_left hx.2 hn
    unfold val; grind

theorem Line.root_eq (hm : a.m ≠ 0) (x : Rat) : a.val (a.root x) = x := by
  have he : a.root x * a.m = x-a.b := Rat.div_mul_cancel hm
  unfold val; grind

theorem Line.intersect (hi : i.x ≤ i.y) (h :
    (a.val i.x < x ∧ x < a.val i.y) ∨ (a.val i.y < x ∧ x < a.val i.x)) :
    i.x < a.root x ∧ a.root x < i.y ∧ a.val (a.root x) = x := by
  have hm : a.m ≠ 0 := by
    intro he
    unfold val at h; rw [he,Rat.zero_mul,Rat.zero_mul] at h; grind
  have he := Line.root_eq hm x
  let b := flat x
  have h0 : a.val (a.root x) = b.val (a.root x) := by rw [he,flat_val]
  have hk : ¬avoids i.x i.y (a.root x) := by
    intro hc
    have ho : Below i a b ∨ Below i b a := by
      by_cases hl : b.m ≤ a.m
      · exact Line.order_at h0 hl hc
      · exact (Line.order_at h0.symm (Rat.le_of_lt (Rat.not_le.mp hl)) hc).symm
    rcases ho with hl|hl <;> have hf := hl i.x ⟨Rat.le_refl,hi⟩ <;>
      have hg := hl i.y ⟨hi,Rat.le_refl⟩ <;> simp only [b,Line.flat_val] at hf hg <;> grind
  exact ⟨Rat.not_le.mp (fun e => hk (.inl e)),Rat.not_le.mp (fun e => hk (.inr e)),he⟩
end ConstrainedForest.Piecewise

import LayerCost
/-! A single shifted dyadic grid. Ties go into the lower layer,
so its upper endpoint is closed, matching the finite mesh convention. -/
set_option autoImplicit false
namespace ConstrainedForest
namespace Layers

def unitAt (b : Rat) (i : Int) := b*twoZ i
def indexAt (b x : Rat) := if b * baseTwo x < x then decade x else decade x-1
def layer (b x : Rat) := if 0 < x then unitAt b (indexAt b x) else 0

variable {b x y s : Rat} {i j : Int}
theorem unit_pos (hb : 1 ≤ b) (i : Int) : 0 < unitAt b i :=
  Rat.mul_pos (lt_le (by decide +kernel) hb) (twoZ_pos _)
theorem unit_step (b : Rat) (i : Int) : unitAt b (i+1) = 2*unitAt b i := by
  rw [unitAt,twoZ_succ,unitAt]; grind
theorem unit_gap (hb : 1 ≤ b) (h : i < j) : 2*unitAt b i ≤ unitAt b j := by
  rw [← unit_step]
  exact Rat.mul_le_mul_of_nonneg_left (twoZ_mono (by omega)) (by grind)
theorem layer_span (hb : 1 ≤ b) (hc : b < 2) (hx : 0 < x) :
    0 < layer b x ∧ layer b x < x ∧ x ≤ 2*layer b x := by
  rw [layer,if_pos hx]
  refine ⟨unit_pos hb _,?_⟩
  obtain ⟨hl,hr⟩ := decade_bounds hx
  have ha : 0 ≤ baseTwo x := Rat.le_of_lt (twoZ_pos _)
  have hs := Rat.mul_le_mul_of_nonneg_right hb ha
  have ht := Rat.mul_lt_mul_of_pos_right hc (show 0 < baseTwo x from twoZ_pos _)
  rw [Rat.one_mul] at hs
  rw [indexAt]; split
  next he =>
    refine ⟨he,?_⟩
    change x ≤ 2*(b*baseTwo x)
    grind
  next he =>
    have hd : 2*unitAt b (decade x-1) = b*baseTwo x := by
      rw [← unit_step,Int.sub_add_cancel]; rfl
    rw [hd]
    exact ⟨by grind,Rat.not_lt.mp he⟩

theorem layer_unique (hb : 1 ≤ b) (hc : b < 2) (hl : unitAt b i < x)
    (hr : x ≤ 2*unitAt b i) : layer b x = unitAt b i := by
  have hx := lt_lt (unit_pos hb _) hl
  have hs := (layer_span hb hc hx).2
  rw [layer,if_pos hx] at hs ⊢
  have h1 : ¬ indexAt b x < i :=
    fun h => Rat.not_lt.mpr (Rat.le_trans hs.2 (unit_gap hb h)) hl
  have h2 : ¬ i < indexAt b x :=
    fun h => Rat.not_lt.mpr (Rat.le_trans hr (unit_gap hb h)) hs.1
  rw [show indexAt b x = i by omega]

theorem separates (hb : 1 ≤ b) (hc : b < 2) (hx : 0 ≤ x) (he : x ≤ y)
    (hd : layer b x ≠ layer b y) :
    x ≤ layer b y ∧ layer b y < y := by
  have hy : 0 < y := Rat.not_le.mp (fun ht => hd (congrArg (layer b)
    (Rat.le_antisymm he (Rat.le_trans ht hx))))
  have hh := layer_span hb hc hy
  refine ⟨?_,hh.2.1⟩
  apply Rat.not_lt.mp
  intro hl
  have hu := Rat.le_trans he hh.2.2
  have hy' : layer b y = unitAt b (indexAt b y) := if_pos hy
  rw [hy'] at hl hu hd
  exact hd (layer_unique hb hc hl hu)
theorem zero (b : Rat) : layer b 0 = 0 := if_neg (Rat.not_lt.mpr Rat.le_refl)
end Layers
end ConstrainedForest

import PieceOrder
/-! Finite coarea between arbitrary levels. Only sampled function
values inside the open band affect the mesh. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Kruskal
def clipped (a b x : Rat) := if x ≤ a then 0 else if b ≤ x then b-a else x-a
def over (x y s : Rat) := decide (s < x) != decide (s < y)
def variationBand (a b x y : Rat) := gap (clipped a b x) (clipped a b y)

variable {a b x y z k : Rat}
theorem clip_zero (b : Rat) (hx : x ≤ a) : clipped a b x = 0 := by rw [clipped,if_pos hx]
theorem clip_full (h : a ≤ b) (hx : b ≤ x) : clipped a b x = b-a := by
  unfold clipped
  split
  next he =>
    rw [Rat.le_antisymm h (Rat.le_trans hx he)]
    grind
  rfl
theorem clip_range (h : a ≤ b) (x : Rat) : 0 ≤ clipped a b x ∧ clipped a b x ≤ b-a := by
  unfold clipped; split <;> (try split) <;> grind
theorem clip_step (h : a ≤ b) (hxy : x ≤ y) :
    clipped a b x ≤ clipped a b y ∧ clipped a b y - clipped a b x ≤ y-x := by
  unfold clipped
  by_cases e : x ≤ a
  · rw [if_pos e]
    split <;> (try split) <;> grind
  · have hy : ¬y ≤ a := fun ha => e (Rat.le_trans hxy ha)
    rw [if_neg e,if_neg hy]
    split <;> split <;> grind
theorem clip_move (h : a ≤ b) (hx : x ≤ z+y) (hz : 0 ≤ z) :
    clipped a b x ≤ z+clipped a b y := by
  by_cases he : x ≤ y
  · exact Rat.le_trans (clip_step h he).1 (by grind)
  · have := (clip_step h (Rat.le_of_lt (Rat.not_le.mp he))).2
    grind
theorem variation_le (h : a ≤ b) (hx : x ≤ z+y) (hy : y ≤ z+x) (hz : 0 ≤ z) :
    variationBand a b x y ≤ z := by
  have := clip_move h hx hz
  have := clip_move h hy hz
  apply gap_le.mpr; grind
theorem variation_inactive (hx : x ≤ a) (hy : y ≤ a) : variationBand a b x y = 0 := by
  rw [variationBand,clip_zero b hx,clip_zero b hy,gap_diag]

theorem clip_cap (h : a ≤ b) (hk : b ≤ k) :
    clipped a b (least x k) = clipped a b x := by
  unfold least
  split
  · rfl
  next he =>
    have hx := Rat.le_trans hk (Rat.le_of_lt (Rat.not_le.mp he))
    rw [clip_full h hk,clip_full h hx]

theorem Part.clipped_eq {xs : List Rat} {ds : Mesh} (h : Part a b xs ds) (hx : x ∈ xs) :
    area ds (below x) = clipped a b x := by
  unfold clipped
  split
  next he => exact h.zero he
  next he =>
    split
    next hf => exact h.full hf
    next hf => exact h.below_eq _ hx (Rat.le_of_lt (Rat.not_le.mp he)) (Rat.le_of_lt (Rat.not_le.mp hf))

theorem over_order (h : x ≤ y) :
    (fun s => ind (over x y s)) = fun s => below y s - below x s := by
  funext s
  by_cases hx : s < x <;> by_cases hy : s < y <;> simp [over,below,hx,hy] <;> grind

theorem over_sym (x y : Rat) : over x y = over y x := by
  funext s; unfold over; cases decide (s < x) <;> cases decide (s < y) <;> rfl

theorem Part.band_measure {xs : List Rat} {ds : Mesh} (h : Part a b xs ds)
    (hab : a ≤ b) (hx : x ∈ xs) (hy : y ∈ xs) :
    area ds (fun s => ind (over x y s)) = variationBand a b x y := by
  by_cases hxy : x ≤ y
  · rw [over_order hxy,area_sub,h.clipped_eq hx,h.clipped_eq hy,
      variationBand,gap,if_pos (clip_step hab hxy).1]
  · have hyx := Rat.le_of_lt (Rat.not_le.mp hxy)
    rw [over_sym,over_order hyx,area_sub,h.clipped_eq hx,h.clipped_eq hy,
      variationBand,gap_comm,gap,if_pos (clip_step hab hyx).1]
end ConstrainedForest

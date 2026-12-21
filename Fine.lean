import Schedule
/-! A numerical label for each fine level. Use the left endpoint
in regular intervals to distinguish the two sides of a reset. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
theorem raw_adjacent (k : Nat) (p : Rat) : raw k 1 p = raw k 0 p + pitch k p := by
  have aux : ∀ t : Rat, (t+1).floor = t.floor+1 := by
    intro t
    have := floor_interval t
    apply floor_eq <;> rw [Rat.intCast_add,Rat.intCast_one] <;> grind
  unfold raw digit
  rw [aux,Rat.add_zero,Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul]
theorem raw_left (k : Nat) (p : Rat) : raw k 0 p ≤ p := by
  unfold raw digit
  rw [Rat.add_zero]
  have he := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (p/pitch k p))
      (Rat.le_of_lt (pitch_pos k p))
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt (pitch_pos _ _))] at he

def fine (q : Phase) (p : Rat) :=
  if 0 < p then
    if buffer q (decade p) then p else raw (resolution q (decade p)) 0 p
  else 0

theorem fine_zero (q : Phase) : fine q 0 = 0 := by
  rw [fine,if_neg (Rat.not_lt.mpr Rat.le_refl)]

theorem fine_range (q : Phase) {p : Rat} (hp : 0 < p) :
    baseTwo p ≤ fine q p ∧ fine q p ≤ p := by
  rw [fine,if_pos hp]
  split
  · exact ⟨(decade_bounds hp).1,Rat.le_refl⟩
  · exact ⟨(raw_band _ hp Rat.le_refl (by decide +kernel)).1,raw_left _ _⟩

theorem right_strict (q : Phase) {p : Rat} (hp : 0 < p) : baseTwo p < coarse q p := by
  rw [coarse,if_pos hp,raw_adjacent]
  have he := (raw_band (resolution q (decade p)) hp Rat.le_refl (by decide +kernel)).1
  exact (show ∀ a b c : Rat, a ≤ b → 0 < c → a < b+c by intros; grind) _ _ _ he (pitch_pos _ _)

theorem across (q : Phase) {p r : Rat} (hp : 0 < p) (hr : 0 < r) (h : decade p < decade r) :
    fine q p < fine q r ∧ coarse q p < coarse q r := by
  have h1 : 2*baseTwo p ≤ baseTwo r := twoZ_gap h
  exact ⟨le_lt (fine_range q hp).2 (lt_le (decade_bounds hp).2
    (Rat.le_trans h1 (fine_range q hr).1)),
    le_lt (Rat.le_trans (coarse_bound q hp).2.2 h1) (right_strict q hr)⟩

theorem fine_order (q : Phase) : Kruskal.MonoOn (fine q) := by
  intro p r hp hle
  by_cases h : 0 < p
  · have hr := lt_le h hle
    by_cases he : decade p = decade r
    · rw [fine,if_pos h,fine,if_pos hr,he]
      split
      · exact hle
      · exact raw_mono h hle Rat.le_refl (by decide +kernel) (fun _ => rfl)
    · exact Rat.le_of_lt (across q h hr (by have := decade_mono h hle; omega)).1
  · have hz := Rat.le_antisymm (Rat.not_lt.mp h) hp
    rw [hz,fine_zero]
    by_cases hr : 0 < r
    · exact Rat.le_trans (Rat.le_of_lt (twoZ_pos _)) (fine_range q hr).1
    · rw [Rat.le_antisymm (Rat.not_lt.mp hr) (Rat.le_trans hp hle),fine_zero]
      exact Rat.le_refl

theorem fine_refines (q : Phase) {p r : Rat} (hp : 0 < p) (hr : 0 < r)
    (he : fine q p = fine q r) :
    decade p = decade r ∧ coarse q p = coarse q r ∧
    (buffer q (decade p) = true → p = r) := by
  have hi : decade p = decade r := by
    have hx : ¬decade p < decade r := fun h =>
      Rat.not_lt.mpr (by rw [he]; exact Rat.le_refl) (across q hp hr h).1
    have hy : ¬decade r < decade p := fun h =>
      Rat.not_lt.mpr (by rw [he]; exact Rat.le_refl) (across q hr hp h).1
    omega
  refine ⟨hi,?_⟩
  rw [fine,if_pos hp,fine,if_pos hr,← hi] at he
  split at he
  · exact ⟨congrArg _ he,fun _ => he⟩
  next hn =>
    have hh : ∀ k, pitch k r = pitch k p := by intro k; rw [pitch,pitch,baseTwo,baseTwo,hi]
    rw [coarse,if_pos hp,coarse,if_pos hr,← hi,raw_adjacent,raw_adjacent,he,hh]
    exact ⟨rfl,fun h => False.elim (hn h)⟩
end ConstrainedForest.Rounding

import LocalPacking
/-! Proportional selection on positive occurrences. If the list
contains duplicates their weights add in all marginal tests. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type}

theorem inv_right {z : Rat} (hz : 0 < z) : (1/z)*z = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hz)
theorem inv_pos {z : Rat} (hz : 0 < z) : 0 < 1/z :=
  Rat.lt_of_mul_lt_mul_right (by rw [Rat.zero_mul,inv_right hz]; decide +kernel)
    (Rat.le_of_lt hz)

namespace Law
variable (xs : List α) (w : α → Rat)
def proportional : Law α :=
  (xs.filter fun a => decide (0 < w a)).map fun a => ⟨(1/rs xs w)*w a,a⟩

variable {xs w} {i : Outcome α}
theorem proportional_mem : i ∈ proportional xs w ↔
    i.val ∈ xs ∧ 0 < w i.val ∧ i.prob = (1/rs xs w)*w i.val := by
  cases i
  simp [proportional]
  grind

theorem proportional_count (xs : List α) (w : α → Rat) :
    (proportional xs w).length ≤ xs.length := by
  rw [proportional,List.length_map]
  exact List.length_filter_le _ _

theorem proportional_mean (hn : Nonnegative xs w) (f : α → Rat) :
    (proportional xs w).mean f = (1/rs xs w)*rs xs (fun i => w i*f i) := by
  rw [mean,proportional,rs_map,rs_filter,← rs_smul]
  apply rs_congr
  intro a ha
  dsimp only
  by_cases he : 0 < w a
  · simp [he,Rat.mul_assoc]
  · simp [Rat.le_antisymm (Rat.not_lt.mp he) (hn _ ha)]

theorem proportional_valid (hn : Nonnegative xs w) (ht : 0 < rs xs w) :
    (proportional xs w).Valid := by
  constructor
  · intro i hi
    obtain ⟨_,ha,he⟩ := proportional_mem.mp hi
    rw [he]
    exact Rat.mul_pos (inv_pos ht) ha
  · rw [← mean_one,proportional_mean hn]
    simpa only [Rat.mul_one] using inv_right ht

theorem proportional_scaled (hn : Nonnegative xs w) (ht : 0 < rs xs w) (f : α → Rat) :
    rs xs w * (proportional xs w).mean f = rs xs (fun i => w i*f i) := by
  rw [proportional_mean hn,← Rat.mul_assoc,Rat.mul_comm (rs xs w),inv_right ht,Rat.one_mul]

def singles (xs : List α) (r : α → Rat) := (proportional xs r).push (fun a => [a])

theorem singles_mean (hn : Nonnegative xs w) (f : α → Rat) :
    (singles xs w).mean (fun t => rs t f) = (1/rs xs w)*rs xs (fun i => w i*f i) := by
  rw [singles,mean_push,proportional_mean hn]; simp

theorem singles_capacity (hn : Nonnegative xs w) {v : Rat} (hv : 1/rs xs w ≤ v) :
    Capacity xs (fun i => v*w i) (singles xs w) := by
  intro f hf
  rw [singles_mean hn]
  simp only [Rat.mul_assoc,rs_smul]
  exact Rat.mul_le_mul_of_nonneg_right hv
    (rs_nonneg fun i hi => Rat.mul_nonneg (hn i hi) (hf i hi))
end Law
end ConstrainedForest

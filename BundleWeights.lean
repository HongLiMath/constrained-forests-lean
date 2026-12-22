import Synchronized
/-! Aggregate repeated labels and parallel links by an arbitrary
finite projection. Selection within each fiber is proportional. -/
set_option autoImplicit false
namespace ConstrainedForest.Bundle
variable {α β : Type} [DecidableEq β] (p : α → β) (xs : List α) (r : α → Rat)
def keys := reps Eq (xs.map p)
def group (b : β) := xs.filter (fun i => decide (p i = b))
def weight (b : β) := rs (group p xs b) r
def splitLaw (b : β) := Law.proportional (group p xs b) r

theorem distinct : (keys p xs).Nodup := reps_nodup _ _ fun _ _ => rfl
theorem key_iff {b : β} : b ∈ keys p xs ↔ ∃ i ∈ xs, p i = b := by
  constructor
  · exact fun hb => List.mem_map.mp (reps_sub Eq _ _ hb)
  · intro he
    obtain ⟨c,hc,rfl⟩ := reps_cover Eq _ (List.mem_map.mpr he) rfl
    exact hc
theorem mem_group {b : β} {i : α} :
    i ∈ group p xs b ↔ i ∈ xs ∧ p i = b := by simp [group]

theorem sum_groups (f : α → Rat) :
    rs (keys p xs) (fun b => rs (group p xs b) f) = rs xs f := by
  simp only [group,rs_filter]
  rw [rs_swap (keys p xs) xs (fun b i => ind (decide (p i = b))*f i)]
  apply rs_congr
  intro i hi
  rw [rs_single (distinct p xs) ((key_iff p xs).mpr ⟨i,hi,rfl⟩)]
  · simp
  · intro b _ he
    simp [Ne.symm he]

theorem sum_weight (f : β → Rat) :
    rs (keys p xs) (fun b => weight p xs r b*f b) = rs xs (fun i => r i*f (p i)) := by
  refine Eq.trans ?_ (sum_groups p xs (fun i => r i*f (p i)))
  apply rs_congr
  intro b _
  rw [weight,← rs_mul]
  apply rs_congr
  intro i hi
  rw [((mem_group p xs).mp hi).2]

variable {r xs}
theorem group_nn (h : Nonnegative xs r) (b : β) : Nonnegative (group p xs b) r :=
  fun _ hi => h _ ((mem_group p xs).mp hi).1

theorem nonneg (h : Nonnegative xs r) (b : β) : 0 ≤ weight p xs r b :=
  rs_nonneg (group_nn p h b)

theorem valid (h : Nonnegative xs r) {b : β} (hb : 0 < weight p xs r b) :
    (splitLaw p xs r b).Valid :=
  Law.proportional_valid (group_nn p h b) hb

theorem split_sum (h : Nonnegative xs r) (f : α → Rat) :
    rs (keys p xs) (fun b => weight p xs r b*(splitLaw p xs r b).mean f) =
      rs xs (fun i => r i*f i) := by
  refine Eq.trans ?_ (sum_groups p xs (fun i => r i*f i))
  apply rs_congr
  intro b _
  by_cases hb : 0 < weight p xs r b
  · exact Law.proportional_scaled (group_nn p h b) hb f
  · have he := Rat.le_antisymm (Rat.not_lt.mp hb) (nonneg p h b)
    rw [he,Rat.zero_mul]
    symm
    apply rs_eq_zero
    intro i hi
    have hi' := rs_ge (group_nn p h b) hi
    change r i ≤ weight p xs r b at hi'
    rw [he] at hi'
    rw [Rat.le_antisymm hi' (group_nn p h b _ hi),Rat.zero_mul]
end ConstrainedForest.Bundle

import CycleCode
/-! Maximum-weight neighborhoods in a reflexive graph with bounded independent sets. -/
set_option autoImplicit false
namespace ConstrainedForest.Heaviest
variable {α : Type} (R : α → α → Prop) [∀ i j, Decidable (R i j)] (C : List α) (p : α → Rat)
def around (j : α) := rs C (fun i => ind (decide (R i j))*p i)
def winner := argmin (fun j => -around R C p j) C
def chosen (i : α) :=
  match winner R C p with
  | none => false
  | some j => decide (R i j)

variable {R C p} {q : Nat} {i j : α}
theorem member (h : winner R C p=some j) : j ∈ C := (argmin_spec h).1
theorem relation (h : winner R C p=some j) : chosen R C p i=true ↔ R i j := by
  simp [chosen,h]

theorem dominates (h : winner R C p=some j) (hi : i ∈ C) :
    around R C p i ≤ around R C p j := by
  have hx : -around R C p j ≤ -around R C p i := (argmin_spec h).2 i hi
  grind

theorem lower (hr : ∀ i ∈ C, R i i) (hp : ∀ i ∈ C, 0 ≤ p i) :
    rs C p ≤ rs (reps R C) (around R C p) := by
  unfold around
  rw [rs_swap]
  apply rs_mono
  intro i hi
  obtain ⟨j,hj,he⟩ := reps_cover R C hi (hr i hi)
  have hx := rs_ge (xs:=reps R C) (f:=fun j => ind (decide (R i j))*p i)
    (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (hp _ hi)) hj
  simpa [he] using hx

theorem price (hr : ∀ i ∈ C, R i i) (hp : ∀ i ∈ C, 0 ≤ p i) (hq : (reps R C).length ≤ q) :
    rs C p ≤ (q:Rat)*rs C (fun i => ind (chosen R C p i)*p i) := by
  by_cases hz : C=[]
  · subst C;simp [Rat.le_refl]
  obtain ⟨j,hj⟩ : ∃ j, winner R C p=some j := argmin_exists (List.exists_mem_of_ne_nil C hz)
  have hu : rs (reps R C) (around R C p) ≤ rs (reps R C) (fun _ => around R C p j) :=
    rs_mono fun i hi => dominates hj (reps_sub R C _ hi)
  rw [rs_const] at hu
  have hn : 0 ≤ around R C p j := rs_nonneg fun _ hi =>
    Rat.mul_nonneg (ind_nonneg _) (hp _ hi)
  have hh := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hq) hn
  simp only [chosen,hj]
  exact Rat.le_trans (lower hr hp) (Rat.le_trans hu hh)
end ConstrainedForest.Heaviest

import ThreeSides
/-! The number of non-background color boundaries separating a pair. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet
variable {l : Nat}

def exposure (a b : Color l) :=
  rs (List.finRange l) (fun i => ind (flag i a != flag i b))
@[simp] theorem exposure_same (a : Color l) : exposure a a = 0 := by simp [exposure]
theorem exposure_symm (a b : Color l) : exposure a b = exposure b a :=
  rs_congr (fun _ _ => by rw [bne_comm])
theorem exposure_none (i : Fin l) : exposure (some i) none = 1 := by
  unfold exposure
  rw [rs_one (a:=i)]
  · simp [flag]
  · intro j hj; simp [flag,Ne.symm hj]

theorem exposure_some {i j : Fin l} (h : i ≠ j) : exposure (some i) (some j) = 2 := by
  have ht : ∀ k, ind (flag k (some i) != flag k (some j)) =
      ind (flag k (some i)) + ind (flag k (some j)) := by
    intro k
    by_cases hi : i = k
    · rw [← hi]; simp [flag,Ne.symm h]
    · simp [flag,hi]
  have one : ∀ a : Fin l, rs (List.finRange l) (fun k => ind (flag k (some a))) = 1 := by
    intro a
    rw [rs_one (a:=a)]
    · simp [flag]
    · intro b hb; simp [flag,Ne.symm hb]
  unfold exposure
  rw [rs_congr (fun k _ => ht k),rs_add,one,one]
  decide +kernel

variable (I : Instance) (X : Fin l → I.Cut)
def conflict : Color l → Color l → Bool
  | some i, some j => decide (i ≠ j) && I.f (cup (X i) (X j))
  | _,_ => false
def quarter (a b : Color l) := (1/4:Rat)*(2*exposure a b-ind (conflict I X a b))

theorem conflict_iff {a b : Color l} : conflict I X a b = true ↔
    ∃ i j, i ≠ j ∧ a = some i ∧ b = some j ∧ I.f (cup (X i) (X j)) = true := by
  cases a <;> cases b <;> simp [conflict]
  grind
theorem conflict_symm (a b : Color l) : conflict I X a b = conflict I X b a := by
  cases a <;> cases b <;> simp only [conflict]
  rw [cup_comm]; congr 1; apply Bool.eq_iff_iff.mpr; simp [ne_comm]
@[simp] theorem quarter_diag (a : Color l) : quarter I X a a = 0 := by
  cases a <;> simp [quarter,conflict] <;> decide +kernel
theorem quarter_symm (a b : Color l) : quarter I X a b = quarter I X b a := by
  rw [quarter,quarter,conflict_symm,exposure_symm]
theorem quarter_range {a b : Color l} (h : a ≠ b) :
    1/2 ≤ quarter I X a b ∧ quarter I X a b ≤ 1 := by
  cases a with
  | none =>
    cases b with
    | none => contradiction
    | some j => rw [quarter_symm,quarter,exposure_none]; simp [conflict] <;> decide +kernel
  | some i =>
    cases b with
    | none => rw [quarter,exposure_none]; simp [conflict] <;> decide +kernel
    | some j =>
      rw [quarter,exposure_some (fun h' => h (congrArg some h'))]
      cases conflict I X (some i) (some j) <;> decide +kernel

theorem quarter_valid : Charge (quarter I X) := by
  have hh : ∀ a b, 0 ≤ quarter I X a b ∧ quarter I X a b ≤ 1 := by
    intro a b
    by_cases he : a=b
    · rw [he,quarter_diag]; decide +kernel
    · have := quarter_range I X he
      grind
  refine ⟨⟨quarter_diag I X,quarter_symm I X,fun _ _ => (hh _ _).2,
    fun _ _ => Rat.le_trans (by decide +kernel) (hh _ _).1⟩,fun _ _ => (hh _ _).1,?_⟩
  intro a b c
  by_cases he : a=b
  · rw [he,quarter_diag,Rat.zero_add]; exact Rat.le_refl
  by_cases hf : b=c
  · rw [hf,quarter_diag,Rat.add_zero]; exact Rat.le_refl
  have := quarter_range I X he
  have := quarter_range I X hf
  have := (hh a c).2
  grind
end ConstrainedForest.Instance.TrailSystem

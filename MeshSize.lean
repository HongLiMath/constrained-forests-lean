import Mesh
/-! The shared partition has at most one more atom than breakpoints,
including when some breakpoints are equal or lie outside the range. -/
set_option autoImplicit false
namespace ConstrainedForest
def interiorCuts (a b : Rat) (xs : List Rat) :=
  (xs.filter fun x => decide (a < x ∧ x < b)).length

theorem split_cuts {a x b : Rat} (h : a < x ∧ x < b) (xs : List Rat) :
    interiorCuts a x xs + interiorCuts x b xs ≤ interiorCuts a b xs := by
  unfold interiorCuts
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> grind

theorem mesh_size_aux (a b : Rat) (xs : List Rat) :
    (mesh a b xs).length ≤ interiorCuts a b xs + 1 := by
  induction xs generalizing a b with
  | nil => simp [mesh,interiorCuts]; split <;> simp
  | cons x xs ih =>
    rw [mesh]
    split
    next h =>
      rw [List.length_append]
      have hu : interiorCuts a b (x::xs) = interiorCuts a b xs + 1 := by
        simp [interiorCuts,h]
      rw [hu]
      have := split_cuts h xs
      have := ih a x
      have := ih x b
      omega
    next h =>
      have hu : interiorCuts a b (x::xs) = interiorCuts a b xs := by
        simp only [interiorCuts,List.filter_cons,decide_eq_true_eq,if_neg h]
      rw [hu]
      exact ih a b

theorem mesh_size (a b : Rat) (xs : List Rat) :
    (mesh a b xs).length ≤ xs.length + 1 :=
  Nat.le_trans (mesh_size_aux _ _ _) (Nat.add_le_add_right (List.length_filter_le _ _) _)
end ConstrainedForest

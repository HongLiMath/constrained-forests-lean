import Walk
/-! Deterministic splitting at finitely many rational breakpoints.
Even a copy of length zero contributes one degenerate interval. -/
set_option autoImplicit false
namespace ConstrainedForest
namespace Piecewise

def avoids (s t a : Rat) := a ≤ s ∨ t ≤ a

structure Cell (xs : List Rat) (i : Leg Rat) : Prop where
  order : i.x ≤ i.y
  size : i.len = i.y-i.x
  clear : ∀ a ∈ xs, avoids i.x i.y a

def divide (s t : Rat) : List Rat → List (Leg Rat)
  | [] => [⟨s,t,t-s⟩]
  | a::xs => if s < a ∧ a < t then divide s a xs ++ divide a t xs else divide s t xs

variable {s t a : Rat} {xs ys : List Rat} {is : List (Leg Rat)} {i : Leg Rat}
theorem cell_bounds (h : Walk (Cell xs) s is t) :
    s ≤ t ∧ span is = t-s ∧ ∀ i ∈ is, s ≤ i.x ∧ i.y ≤ t := by
  induction h with
  | nil => exact ⟨Rat.le_refl,by simp; grind,by simp⟩
  | @cons i is z hi _ ih =>
    obtain ⟨ho,hl,hm⟩ := ih
    refine ⟨Rat.le_trans hi.order ho,?_,?_⟩
    · rw [span_cons,hi.size,hl]; grind
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨Rat.le_refl,ho⟩
      · exact ⟨Rat.le_trans hi.order (hm j hj).1,(hm j hj).2⟩

theorem extend (h : Walk (Cell xs) s is t) (ha : avoids s t a) :
    Walk (Cell (a::xs)) s is t := by
  apply h.weaken
  intro i hi hv
  refine ⟨hv.order,hv.size,?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · have hh := (cell_bounds h).2.2 i hi
    exact ha.elim (fun q => .inl (Rat.le_trans q hh.1)) (fun q => .inr (Rat.le_trans hh.2 q))
  · exact hv.clear b hb

theorem divides (h : s ≤ t) (xs : List Rat) :
    Walk (Cell xs) s (divide s t xs) t := by
  induction xs generalizing s t with
  | nil => exact Walk.one (i:=⟨s,t,t-s⟩) ⟨h,rfl,by simp⟩
  | cons a xs ih =>
    rw [divide]
    split
    next ha =>
      exact (extend (ih (Rat.le_of_lt ha.1)) (.inr Rat.le_refl)).append
        (extend (ih (Rat.le_of_lt ha.2)) (.inl Rat.le_refl))
    next ha => exact extend (ih h) (by unfold avoids; grind)

theorem cell_of_mem (h : s ≤ t) (hi : i ∈ divide s t xs) :
    Cell xs i ∧ s ≤ i.x ∧ i.y ≤ t :=
  ⟨(divides h xs).each _ hi,(cell_bounds (divides h xs)).2.2 _ hi⟩

theorem span_divide (h : s ≤ t) (xs : List Rat) : span (divide s t xs) = t-s :=
  (cell_bounds (divides h xs)).2.1

theorem no_split {a s t : Rat} (ha : avoids s t a)
    (hu : s ≤ a) (hv : a ≤ t) : a = s ∨ a = t := by
  exact ha.elim (fun q => .inl (Rat.le_antisymm q hu)) (fun q => .inr (Rat.le_antisymm hv q))

theorem cell_count (h : s ≤ t) (xs : List Rat) :
    (divide s t xs).length ≤ 1 + (xs.filter (fun a => decide (s < a ∧ a < t))).length := by
  induction xs generalizing s t with
  | nil => simp [divide]
  | cons a xs ih =>
    rw [divide,List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    next ha =>
      have hk : (xs.filter (fun b => decide (s < b ∧ b < a))).length +
          (xs.filter (fun b => decide (a < b ∧ b < t))).length ≤
          (xs.filter (fun b => decide (s < b ∧ b < t))).length := by
        clear ih
        induction xs with
        | nil => simp
        | cons b bs j =>
          simp only [List.filter_cons,decide_eq_true_eq]
          split <;> split <;> split <;> try simp only [List.length_cons]
          all_goals first | omega | grind
      have := ih (Rat.le_of_lt ha.1)
      have := ih (Rat.le_of_lt ha.2)
      rw [List.length_append,List.length_cons]
      omega
    · exact ih h

theorem linear_count (h : s ≤ t) (xs : List Rat) : (divide s t xs).length ≤ 1+xs.length :=
  Nat.le_trans (cell_count h xs) (Nat.add_le_add_left (List.length_filter_le _ _) _)
end Piecewise
end ConstrainedForest

import SetAside
/-! Keep one representative for each class appearing in a list, without
enumerating the ground set or postulating a partition oracle. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} (R : α → α → Prop) [∀ x y, Decidable (R x y)]

def reps : List α → List α
  | [] => []
  | x::xs =>
    let ys := reps xs
    if ys.any (fun y => decide (R x y)) then ys else x::ys

theorem reps_sub (xs : List α) : ∀ a ∈ reps R xs, a ∈ xs := by
  induction xs with
  | nil => simp only [reps]; exact fun _ h => h
  | cons x xs ih =>
    rw [reps]
    split
    · exact fun a ha => List.mem_cons_of_mem _ (ih a ha)
    · intro a ha
      rcases List.mem_cons.mp ha with ha|ha
      · exact List.mem_cons.mpr (.inl ha)
      · exact List.mem_cons_of_mem _ (ih _ ha)

theorem reps_sep (xs : List α) : (reps R xs).Pairwise (fun a b => ¬R a b) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [reps]
    split
    · exact ih
    next h =>
      exact .cons (fun a ha he => h (List.any_eq_true.mpr ⟨a,ha,decide_eq_true he⟩)) ih

theorem reps_cover (xs : List α) {a : α} (ha : a ∈ xs) (hr : R a a) :
    ∃ b ∈ reps R xs, R a b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [reps]
    rcases List.mem_cons.mp ha with ha|ha
    · subst x
      split
      next h =>
        obtain ⟨b,hb,he⟩ := List.any_eq_true.mp h
        exact ⟨b,hb,of_decide_eq_true he⟩
      · exact ⟨a,List.mem_cons_self,hr⟩
    · obtain ⟨b,hb,he⟩ := ih ha
      split
      · exact ⟨b,hb,he⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

theorem reps_eq {xs : List α} {x y : α} (hx : x ∈ reps R xs) (hy : y ∈ reps R xs)
    (h : R x y) (h' : R y x) : x = y := by
  have aux : ∀ ys : List α, ys.Pairwise (fun a b => ¬R a b) → x ∈ ys → y ∈ ys → x = y := by
    intro ys hs
    induction hs with
    | nil => simp
    | cons ha _ ih =>
      intro hx hy
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        rcases List.mem_cons.mp hy with hy | hy
        · exact hy.symm
        · exact False.elim (ha _ hy h)
      · rcases List.mem_cons.mp hy with hy|hy
        · subst y; exact False.elim (ha _ hx h')
        · exact ih hx hy
  exact aux _ (reps_sep R xs) hx hy

theorem reps_nodup (xs : List α) (hr : ∀ a ∈ xs, R a a) : (reps R xs).Nodup := by
  apply (reps_sep R xs).imp_of_mem
  intro a b ha _ h e
  subst b
  exact h (hr _ (reps_sub R xs _ ha))
end ConstrainedForest

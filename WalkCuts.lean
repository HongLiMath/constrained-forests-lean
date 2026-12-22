import ChainBudget
/-! Splitting a simple walk at a pair of consecutive vertices. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {T : Graph α} {U V W : List α} {a b c : α}

omit [DecidableEq α] in
theorem split_last (h : U ≠ []) : ∃ V a, U = V ++ [a] := by
  induction U with
  | nil => contradiction
  | cons a U ih =>
    by_cases he : U=[]
    · exact ⟨[],a,by rw [he]; rfl⟩
    obtain ⟨V,b,rfl⟩ := ih he
    exact ⟨a::V,b,rfl⟩

theorem follows_tail (h : follows T (a::U) = true) : follows T U = true := by
  cases U with
  | nil => rfl
  | cons => exact (Bool.and_eq_true _ _ |>.mp h).2

theorem follows_left (h : follows T (U++V) = true) : follows T U = true := by
  induction U with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons b L =>
      rw [List.cons_append,List.cons_append,follows,Bool.and_eq_true] at h
      exact Bool.and_eq_true _ _ |>.mpr ⟨h.1,ih h.2⟩

theorem follows_right (h : follows T (U++V) = true) : follows T V = true := by
  induction U with
  | nil => exact h
  | cons _ _ ih => exact ih (follows_tail h)

theorem follows_bridge (h : follows T (U ++ a::b::V) = true) : Adj T a b :=
  of_decide_eq_true ((Bool.and_eq_true _ _ |>.mp (follows_right h)).1)

theorem walk_constant {X : BSet α} (h : follows T U = true)
    (he : Coherent U T X) : Constant U X := by
  induction U with
  | nil => simp [Constant]
  | cons a L ih =>
    have hh := ih (follows_tail h) (he.restrict (fun _ hm => List.mem_cons_of_mem _ hm))
    have hs : ∀ b ∈ L, X a = X b := by
      intro b hb
      cases L with
      | nil => contradiction
      | cons c L =>
        have ha : Adj T a c := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
        exact (he _ List.mem_cons_self _ (by simp) ha).trans (hh c List.mem_cons_self _ hb)
    intro b hb0 c hc0
    rcases List.mem_cons.mp hb0 with rfl|hb <;> rcases List.mem_cons.mp hc0 with rfl|hc
    · rfl
    · exact hs _ hc
    · exact (hs _ hb).symm
    · exact hh _ hb _ hc

theorem follows_joins (h : follows T U = true) : Joins U T := fun _ hx => walk_constant h hx
end ConstrainedForest.FG

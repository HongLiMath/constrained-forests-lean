import CollapsePrice
/-! A discrete stopping potential independent of price precision. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal

theorem filter_order {α : Type} {p q : α → Bool} (h : ∀ i, p i = true → q i = true)
    (xs : List α) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have hi := h i
    rw [List.filter_cons,List.filter_cons]
    split <;> split <;> first | omega | grind

theorem filter_less {α : Type} {p q : α → Bool} (h : ∀ i, p i = true → q i = true)
    {xs : List α} {a : α} (ha : a ∈ xs) (hp : p a = false) (hq : q a = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.filter_cons,List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · have := filter_order h xs
      simp [hp,hq]
      omega
    · have := ih ha
      have hi := h i
      split <;> split <;> first | omega | grind

variable {n : Nat}
def allPairs (n : Nat) := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)
def positivePairs (d : Table n) := ((allPairs n).filter fun p => decide (0 < d p.1 p.2)).length
theorem pairs_lt {d e : Table n} (h : ∀ a b, e a b ≤ d a b)
    {a b : Fin n} (hd : 0 < d a b) (he : e a b ≤ 0) :
    positivePairs e < positivePairs d := by
  refine filter_less (a:=(a,b)) ?_ ?_ ?_ ?_
  · intro p hp
    exact decide_eq_true (lt_le (of_decide_eq_true hp) (h _ _))
  · simp [allPairs,mem_all]
  · exact decide_eq_false (Rat.not_lt.mpr he)
  · exact decide_eq_true hd

theorem pairs_count (d : Table n) : positivePairs d ≤ n*n := by
  apply Nat.le_trans (List.length_filter_le _ _)
  unfold allPairs
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  have he : ∀ ys : List (Fin n), (ys.map (fun _ => n)).sum = ys.length*n := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [he,List.length_finRange]
  exact Nat.le_refl _
end ConstrainedForest.Kruskal

import BoxDP
/-! Splitting at a lowest ordinate separates the remaining rectangle constraints. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

variable {R : List Box} {W : Window} {B : Box} {F : Table α}

theorem mem_window : W ∈ windows P x n ↔ W.1 ∈ ends P x n ∧ W.2 ∈ ends P x n := by
  cases W
  simp [windows]

theorem children (h : W ∈ windows P x n) (hp : p ∈ P) (hv : live x W p=true) :
    before x W p ∈ windows P x n ∧ after x W p ∈ windows P x n ∧
    (P.filter (live x (before x W p))).length < (P.filter (live x W)).length ∧
    (P.filter (live x (after x W p))).length < (P.filter (live x W)).length := by
  obtain ⟨hl,hr⟩ := mem_window.mp h
  have h1 : x p ∈ ends P x n := by simp [ends];grind
  have h2 : x p+1 ∈ ends P x n := by simp [ends];grind
  refine ⟨mem_window.mpr ⟨hl,h1⟩,mem_window.mpr ⟨h2,hr⟩,?_,?_⟩
  all_goals
    apply Kruskal.filter_less _ hp _ hv
    all_goals simp_all [before,after,live] <;> omega

theorem Feasible.trim {A : Window} (h : Feasible P x y R W S)
    (h1 : W.1 ≤ A.1) (h2 : A.2 ≤ W.2) : Feasible P x y R A (S.filter (live x A)) := by
  constructor
  · intro q hq
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hq
    exact ⟨(h.1 q ha).1,hb⟩
  · intro B hb hi
    have : internal W B=true := by simp [internal] at *; omega
    obtain ⟨q,hq,he⟩ := h.2 _ hb this
    exact ⟨q,List.mem_filter.mpr ⟨hq,by simp [internal,live,hit] at *;omega⟩,he⟩

theorem Feasible.pivot (h : Feasible P x y R W S) (hp : p ∈ S)
    (hy : ∀ a ∈ S, y p ≤ y a)
    (hl : Feasible P x y R (before x W p) (pull F (before x W p)))
    (hr : Feasible P x y R (after x W p) (pull F (after x W p))) :
    Feasible P x y R W (joinAt x F W p) := by
  have hv := (h.1 _ hp).2
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h.1 _ hp
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨ha,hb⟩ := hl.1 _ hq
      exact ⟨ha,by simp [before,live] at *;omega⟩
    · obtain ⟨ha,hb⟩ := hr.1 _ hq
      exact ⟨ha,by simp [after,live] at *;omega⟩
  · intro B hb hi
    by_cases h1 : B.right ≤ x p
    · obtain ⟨q,hq,he⟩ := hl.2 _ hb (by simp [internal,before] at *;omega)
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hq)),he⟩
    by_cases h2 : x p < B.left
    · obtain ⟨q,hq,he⟩ := hr.2 _ hb (by simp [internal,after] at *;omega)
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hq)),he⟩
    obtain ⟨q,hq,he⟩ := h.2 _ hb hi
    have := hy _ hq
    exact ⟨_,List.mem_cons_self,by simp [hit] at he ⊢;omega⟩
end ConstrainedForest.Rect

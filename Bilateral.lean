import QuadPacking
/-! Two-sided positions and the explicit two-by-two matching. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (C : List (List α)) (T : Graph (List α))
    (D : Graph α) (P Q : List α)
def reaches := P.all fun x => Q.any fun y => decide (Adj D x y)
def bilateral := C.all fun R => !decide (Adj T P R) || reaches D P R
def straight (a b c d : α) := decide (Adj D a c) && decide (Adj D b d)
def picked (a b c d : α) := if straight D a b c d then c else d
def spared (a b c d : α) := if straight D a b c d then d else c

variable {C T D P Q} {a b c d : α}
theorem reaches_iff : reaches D P Q = true ↔ ∀ x ∈ P, ∃ y ∈ Q, Adj D x y := by
  simp [reaches]
theorem bilateral_iff : bilateral C T D P = true ↔
    ∀ Q ∈ C, Adj T P Q → reaches D P Q = true := by
  simp only [bilateral,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not]
  grind

theorem matching_two (h1 : reaches D [a,b] [c,d] = true)
    (h2 : reaches D [c,d] [a,b] = true) :
    Adj D a (picked D a b c d) ∧ Adj D b (spared D a b c d) := by
  have hr : Adj D a c ∨ Adj D a d := by
    obtain ⟨x,hx,he⟩ := reaches_iff.mp h1 a (by simp)
    simp at hx
    grind
  have hs : Adj D b c ∨ Adj D b d := by
    obtain ⟨x,hx,he⟩ := reaches_iff.mp h1 b (by simp)
    simp at hx
    grind
  have ht : Adj D a c ∨ Adj D b c := by
    obtain ⟨x,hx,he⟩ := reaches_iff.mp h2 c (by simp)
    simp at hx
    have := he.symm
    grind
  have hu : Adj D a d ∨ Adj D b d := by
    obtain ⟨x,hx,he⟩ := reaches_iff.mp h2 d (by simp)
    simp at hx
    have := he.symm
    grind
  simp only [picked,spared,straight,Bool.and_eq_true,decide_eq_true_iff]
  split <;> grind

theorem picked_mem (D : Graph α) (a b c d : α) :
    picked D a b c d ∈ [c,d] := by unfold picked; split <;> simp
theorem spared_mem (D : Graph α) (a b c d : α) :
    spared D a b c d ∈ [c,d] := by unfold spared; split <;> simp
theorem pick_ne (h : c ≠ d) : picked D a b c d ≠ spared D a b c d := by
  unfold picked spared
  split <;> first | exact h | exact Ne.symm h
end ConstrainedForest.FG

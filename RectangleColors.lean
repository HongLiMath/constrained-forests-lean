import ScaledCopies
/-! Asinowski et al., Corollary 4.1, and a tie-breaking refinement for repeated priced points. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

structure Box where
  left : Nat
  right : Nat
  top : Nat
  deriving DecidableEq

def hit (B : Box) (p : α) := decide (B.left ≤ x p ∧ x p < B.right ∧ y p ≤ B.top)

/-- The distinct-abscissa, integer-coordinate case of the bottomless-rectangle coloring theorem. -/
def Asinowski : Prop := ∀ {n k : Nat}, 0 < k → ∀ x y : Fin n → Nat,
  (∀ i j, x i = x j → i=j) →
  ∃ b : Fin n → Fin k, ∀ B : Box, 3*k-2 ≤ ((List.finRange n).filter (hit x y B)).length →
    ∀ j, ∃ i, hit x y B i=true ∧ b i=j

def refineX {n : Nat} (x : Fin n → Nat) (i : Fin n) := x i*n+i.val
def Box.stretch (B : Box) (n : Nat) : Box := ⟨B.left*n,B.right*n,B.top⟩

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

variable {B : Box}

theorem refined_lt (i : Fin n) (x t : Nat) :
    x*n+i.val < t*n ↔ x<t := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun h' => Nat.not_le.mpr h
      (Nat.le_trans (Nat.mul_le_mul_right _ h') (Nat.le_add_right _ _))
  · intro h
    have := Nat.mul_le_mul_right n (show x+1≤t from h)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
theorem refined_injective (x : Fin n → Nat) (i j : Fin n)
    (he : refineX x i = refineX x j) : i=j := by
  unfold refineX at he
  have hh : x i = x j := by
    have h1 := refined_lt i (x i) (x j)
    have h2 := refined_lt j (x j) (x i)
    omega
  rw [hh] at he
  exact Fin.ext (by omega)
theorem refine_hit (x y : Fin n → Nat) (i : Fin n) (B : Box) :
    hit (refineX x) y (B.stretch n) i = hit x y B i := by
  have h1 := refined_lt i (x i) B.left
  have h2 := refined_lt i (x i) B.right
  apply Bool.eq_iff_iff.mpr
  simp only [hit,decide_eq_true_iff,refineX,Box.stretch]
  omega

theorem color (ha : Asinowski) (hk : 0 < k) (x y : Fin n → Nat) :
    ∃ b : Fin n → Fin k, ∀ B : Box, 3*k ≤
      ((List.finRange n).filter (hit x y B)).length →
      ∀ j, ∃ i, hit x y B i=true ∧ b i=j := by
  obtain ⟨b,hb⟩ := ha hk (refineX x) y (refined_injective x)
  refine ⟨b,fun B h j => ?_⟩
  have he := hb (B.stretch n)
  rw [show hit (refineX x) y (B.stretch n)=hit x y B from funext fun i =>
    refine_hit _ _ i B] at he
  exact he (by omega) j
end ConstrainedForest.Rect

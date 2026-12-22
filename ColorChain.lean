import RootedShore
/-! Transitivity of the zero-difference relation on three comparable shores. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {Z : BSet α} {d : BSet α → Bool} {i j k a : Edge α}

theorem mix_comm (X Y : BSet α) : mixCut X Y=mixCut Y X := by
  funext i
  exact bne_comm
theorem mix_same (X : BSet α) : mixCut X X=nil := by
  funext i
  simp [mixCut,nil]

theorem mix_nested (h : sub X Y) : mixCut X Y=diff Y X := by
  funext i
  cases he : X i with
  | true => simp [mixCut,diff,he,h i he]
  | false => simp [mixCut,diff,he]

theorem chain_three (p : Proper d) (h : sub X Y) (k : sub Y Z) :
    (d (mixCut X Y)=false → d (mixCut X Z)=d (mixCut Y Z)) ∧
    (d (mixCut Y Z)=false → d (mixCut X Z)=d (mixCut X Y)) := by
  rw [mix_nested h,mix_nested (sub_trans h k),mix_nested k]
  exact p.intervals h k

theorem chain_zero (p : Proper d)
    (h : sub X Y ∨ sub Y X) (k : sub Y Z ∨ sub Z Y) (l : sub X Z ∨ sub Z X)
    (h1 : d (mixCut X Y)=false) (h2 : d (mixCut Y Z)=false) :
    d (mixCut X Z)=false := by
  rcases h with h|h <;> rcases k with k|k
  · exact ((chain_three p h k).1 h1).trans h2
  · rw [mix_comm Y Z] at h2
    rcases l with l|l
    · exact ((chain_three p l k).2 h2).symm.trans h1
    · rw [mix_comm]
      exact ((chain_three p l h).2 h1).symm.trans h2
  · rw [mix_comm X Y] at h1
    rcases l with l|l
    · exact ((chain_three p h l).1 h1).symm.trans h2
    · rw [mix_comm]
      exact ((chain_three p k l).1 h2).symm.trans h1
  · rw [mix_comm X Y] at h1
    rw [mix_comm Y Z] at h2
    rw [mix_comm]
    exact ((chain_three p k h).1 h2).trans h1

structure LocalDemand (V : List α) (d : BSet α → Bool)  : Prop extends Proper d where
  localize : ∀ X Y, (∀ i ∈ V, X i=Y i) → d X=d Y
end ConstrainedForest.FG

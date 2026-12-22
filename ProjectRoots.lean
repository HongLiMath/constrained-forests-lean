import CrossingWitness
import Laminar
/-! Orient every split outside the vertex list as at the root before applying the proper-set closure. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

open Circular
variable [DecidableEq α]

theorem rooted_same (V : List α) (x : α) (X : BSet α) :
    Concordant V X (rooted V x X) := by
  intro a ha b hb
  rw [rooted_on ha,rooted_on hb]
  cases X a <;> cases X b <;> cases X x <;> decide

theorem back (hx : x ∈ V) (z : α) : (if z ∈ V then z else x) ∈ V := by
  split <;> assumption

theorem back_change (V : List α) (x y z : α) (X : BSet α) :
    rooted V x X y ≠ rooted V x X z ↔
      X (if y ∈ V then y else x) ≠ X (if z ∈ V then z else x) := by
  have he (a : α) : rooted V x X a=(X (if a ∈ V then a else x) != X x) := by
    by_cases hh : a ∈ V <;> simp [hh,rooted]
  rw [he,he]
  have hh (a b c : Bool) : ((a != c) ≠ (b != c)) ↔ a≠b := by
    cases a <;> cases b <;> cases c <;> decide
  exact hh _ _ _

theorem Tree.laminar_splits (h : Tree V T) (hx : x ∈ V) (hs : InSet T S) :
    ConstrainedForest.laminar (S.map (side V T x)) := by
  intro A ha B hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  exact h.laminar (hs _ hi) (hs _ hj) hx

theorem Tree.separating (h : Tree V T) (hx : x ∈ V)
    (hu : rooted V x X y ≠ rooted V x X z)
    (hc : ∀ i ∈ T, X i.1 ≠ X i.2 → i ∈ S) :
    ∃ A ∈ S.map (side V T x), A y ≠ A z := by
  obtain ⟨i,hi,he,ht⟩ := h.barrier (back hx y) (back hx z) ((back_change _ _ _ _ _).mp hu)
  exact ⟨_,List.mem_map.mpr ⟨i,hc _ hi he,rfl⟩,(back_change V x y z _).mpr ht⟩
end ConstrainedForest.FG

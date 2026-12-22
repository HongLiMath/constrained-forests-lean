import Ink
/-! Color all the designated points simultaneously. First-match labels
also give a well-defined algorithm on inputs outside the separation case. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Paint
abbrev Color (l : Nat) := Option (Fin l)
variable {α : Type} {l : Nat}
def hue (X : Fin l → BSet α) (a : α) : Color l := (List.finRange l).find? fun i => X i a
def apart (X : Fin l → BSet α) := ∀ i j a, X i a = true → X j a = true → i=j

theorem hue_iff {X : Fin l → BSet α} (h : apart X) {a : α} {i : Fin l} :
    hue X a = some i ↔ X i a = true :=
  ⟨fun he => List.find?_some (p:=fun j => X j a) he,
    fun hi => find_unique (mem_all i) hi (fun j _ hj => h i j a hi hj)⟩
theorem hue_cost (X : Fin l → BSet α) (a b : α) :
    ink (hue X a) (hue X b) ≤ rs (List.finRange l) (fun i => ind (X i a != X i b)) := by
  by_cases he : ∀ i, X i a = X i b
  · have hh : hue X a = hue X b := congrArg (List.find? · (List.finRange l)) (funext he)
    rw [hh,ink_same]; exact rs_nonneg (fun _ _ => ind_nonneg _)
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp he
    refine Rat.le_trans (ink_le _ _) (Rat.le_trans ?_ (rs_ge (fun _ _ => ind_nonneg _) (mem_all i)))
    rw [show (X i a != X i b) = true by grind,ind_true]; exact Rat.le_refl
theorem hue_bound (X : Fin l → BSet α) (G : List (Leg α)) :
    changes G (hue X) ≤ rs (List.finRange l) (fun i => Trace.hits G (X i)) := by
  unfold Trace.hits
  rw [rs_swap]
  exact rs_mono (fun _ _ => hue_cost X _ _)
end Paint
namespace Instance.TrailSystem
open Paint Kruskal
variable {I : Instance} {l : Nat} (M : Engine I) (P : I.Cut) (G : Lines I)
    (X : Fin l → I.Cut)
def Engine.paint := hue (fun i => Trace.side P Pin.site G M.solve.cut (X i))
def totalLoad (z : ConstrainedForest.Links I.n) := rs (List.finRange l) (fun i => loadOn z (X i))

theorem Engine.paint_fixed (hc : MinSource M.solve.cut) {a : I.Vertex} (ha : P a = true) :
    M.paint P G X (.site a) = hue X a := by
  apply congrArg (fun p => (List.finRange l).find? p)
  funext i
  exact Trace.fixed hc site_inj P (X i) G a ha
theorem Engine.paint_cost {z : ConstrainedForest.Links I.n}
    (hc : ∀ i, M.need P G (X i) ≤ loadOn z (X i)) :
    I.copySize * changes G (M.paint P G X) ≤ totalLoad (I:=I) X z := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hue_bound (fun i => Trace.side P Pin.site G M.solve.cut (X i)) G) (Rat.le_of_lt I.copy_pos))
  rw [← rs_smul]
  exact rs_mono (fun i _ => hc i)
end Instance.TrailSystem
end ConstrainedForest

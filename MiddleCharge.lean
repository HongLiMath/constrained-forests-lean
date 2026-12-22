import LaneEnds
/-! A bound on the exterior capacity of the middle, including empty and singleton lists. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {Q R : Book I.n}

namespace Corridor
variable (w : H.Corridor d M L a S A Q τ) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include w t h hi

omit w t h hi in
theorem mid_eq (hm : ∃ q, q ∈ Q) :
    H.midLane d M L a S A Q =
      diff A (cup (H.pole d M L a S A Q true) (H.pole d M L a S A Q false)) := by
  unfold midLane
  rw [if_neg (by obtain ⟨q,hq⟩ := hm;cases Q <;> first | contradiction | simp)]

omit w t h hi in
theorem mid_sub (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) (A : I.Cut) (Q : Book I.n) :
    sub (H.midLane d M L a S A Q) A := by
  unfold midLane
  split
  · intro _ hx;contradiction
  · exact fun _ hx => ((Bool.and_eq_true _ _).mp hx).1

theorem mid_charge (hn : 0 ≤ τ) :
    H.arrival d M A (H.midLane d M L a S A Q) ≤ 2*τ+3*uPower 90 := by
  by_cases hm : ∃ q, q ∈ Q
  · have hm' := hm
    obtain ⟨q,hq⟩ := hm'
    obtain ⟨ho,hs,_⟩ := w.light _ hq
    have h1 := (w.exterior t h hi (w.end_wing t h hi hm true)).1
    have h2 := (w.exterior t h hi (w.end_wing t h hi hm false)).1
    have he := w.end_disj t h hi hm
    let B := cup (H.pole d M L a S A Q true) (H.pole d M L a S A Q false)
    rw [mid_eq hm]
    have hh := h.arrival_three (w.end_sub t h hi hm true) (w.end_sub t h hi hm false)
      (show sub (diff A B) A from fun _ hu => ((Bool.and_eq_true _ _).mp hu).1) he
      (by intro i hu;simp [B,diff,cup,hu]) (by intro i hu;simp [B,diff,cup,hu])
    exact (show ∀ u τ x y z r : Rat, 1-τ-u ≤ x → 1-τ-u ≤ y → x+y+z ≤ r →
      r ≤ 2+u → z ≤ 2*τ+3*u by intros;grind) _ _ _ _ _ _ h1 h2 hh (t.contains_bar h hi ho w.block hs)
  · have he : Q=[] := by cases Q with
      | nil => rfl
      | cons q qs => exact False.elim (hm ⟨q,List.mem_cons_self⟩)
    rw [lane_empty he]
    have hz : H.arrival d M A nil=0 := by
      unfold arrival evaluate
      apply rs_eq_zero
      intro e _
      have hn' (i : Node I.n) : up nil i=false := by cases i <;> rfl
      simp [lands,hn',Rat.mul_zero]
    rw [hz]
    exact (show ∀ x y : Rat, 0 ≤ x → 0 ≤ y → 0 ≤ 2*x+3*y by intros;grind) _ _ hn (up_nn _)

end Corridor
end ConstrainedForest.Instance.TrailSystem

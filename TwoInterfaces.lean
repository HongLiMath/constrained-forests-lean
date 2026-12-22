import TrackClosure
/-! The two selected prefix cuts pay every cheap edge that exits
the enclosed set, once or more. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

variable {i j : Nat}
theorem span_difference {F : Nat → Position I} (hl : q.Legal)
    (hs : Subfamily q.kids (F j)) (hn : InSet (F j) (F i)) :
    unite (cutSpan F i j) = diff (unite (F j)) (unite (F i)) := by
  apply BSet.ext
  intro x
  simp only [in_unite,diff,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    in_portion]
  constructor
  · rintro ⟨A,⟨ha,hb⟩,hx⟩
    refine ⟨⟨A,ha,hx⟩,?_⟩
    intro he
    obtain ⟨B,hB,hy⟩ := in_unite.mp he
    have hh := hl.separate _ (hs.incl _ ha) _ (hs.incl _ (hn _ hB)) x hx hy
    exact hb (hh.symm ▸ hB)
  · rintro ⟨⟨A,ha,hx⟩,hh⟩
    exact ⟨A,⟨ha,fun he => hh (in_unite.mpr ⟨A,he,hx⟩)⟩,hx⟩

theorem crossing_diff (e : Link I) (A C : I.Cut) :
    ind (e.across (diff C A)) ≤ ind (e.across A) + ind (e.across C) := by
  have hh : up (diff C A) = diff (up C) (up A) := by funext v; cases v <;> rfl
  unfold Link.across
  rw [hh]
  unfold diff
  cases up A e.src <;> cases up C e.src <;> cases up A e.dst <;> cases up C e.dst <;> decide +kernel

theorem Placed.width_diff (h : H.Placed d y) (hm : H.Ready M) (q : Branch I.n)
    (W : Strand I) (A C : I.Cut) :
    H.widthOn d M q W (diff C A) ≤ H.widthOn d M q W A + H.widthOn d M q W C := by
  rw [widthOn,widthOn,widthOn,← rs_add]
  apply rs_mono
  intro e he
  rw [← Rat.mul_add]
  exact Rat.mul_le_mul_of_nonneg_left (crossing_diff _ _ _) (h.track_nn hm q W e he)
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem interval_cost (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hi : H.goodGate d M q W i = true) (hj : H.goodGate d M q W j = true) (he : i ≤ j) :
    H.cheapDegree d M q (unite (H.stretch d M q W i j)) ≤ (1+ν)+(1+ν) := by
  have hh : j ≤ W.flatten.length := Nat.le_trans (Nat.le_add_right j 2) (good_range hj).2
  have ht := span_difference hl (w.flat.trans (w.gate_order.family j hh))
    (w.gate_order.nested i j he hh)
  rw [w.cheap_inside hl hi hj,stretch,ht]
  exact Rat.le_trans (h.width_diff hm q W _ _)
    (price_add (gate_iff.mp hi).2.2 (gate_iff.mp hj).2.2)
end Line
end ConstrainedForest.Instance.TrailSystem

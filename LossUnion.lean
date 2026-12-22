import TwoInterfaces
/-! The capacity ignored by the cheap graph is a nonnegative measure
on links. Its cut function is subadditive on child unions. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def lostRate (e : Link I) :=
  if e.localAt q && H.cheap d q e then 0 else e.rate H
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

theorem loss_eval (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (A : I.Cut) :
    H.childLoss d M q A = rs (H.inventory d M) (fun i => H.lostRate d q i * ind (i.across A)) := by
  rw [childLoss,Strata.degree,← H.spend_eval,spend,cheapDegree,cheapLocal,localList,rs_filter,rs_filter,
    ← rs_sub]
  apply rs_congr
  intro i _
  unfold lostRate Link.across
  cases h1 : i.localAt q <;> cases h2 : H.cheap d q i <;> simp <;> grind

theorem Placed.lost_nn (h : H.Placed d y) (hm : H.Ready M) (q : Branch I.n)
    (he : e ∈ H.inventory d M) : 0 ≤ H.lostRate d q e := by
  rw [lostRate]
  split
  · exact Rat.le_refl
  · exact rate_nn h hm he

theorem Placed.loss_union (h : H.Placed d y) (hm : H.Ready M)
    (q : Branch I.n) (U : Position I) :
    H.childLoss d M q (unite U) ≤ rs U (H.childLoss d M q) := by
  have ht : H.childLoss d M q = fun A =>
      rs (H.inventory d M) (fun i => H.lostRate d q i*ind (i.across A)) :=
    funext (fun _ => H.loss_eval d M q _)
  rw [ht]
  dsimp only
  rw [rs_swap U (H.inventory d M) (fun A i => H.lostRate d q i*ind (i.across A))]
  apply rs_mono
  intro i hi
  rw [rs_smul]
  apply Rat.mul_le_mul_of_nonneg_left _ (h.lost_nn hm q hi)
  cases he : i.across (unite U) with
  | false => exact rs_nonneg fun _ _ => ind_nonneg _
  | true =>
    obtain ⟨A,ha,hx⟩ := Link.union_child he
    have hh := rs_ge (f:=fun A => ind (i.across A)) (fun _ _ => ind_nonneg _) ha
    dsimp only at hh
    rw [hx] at hh; exact hh
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem loss_inside {i j : Nat} (h : H.Placed d y) (hm : H.Ready M)
    (hj : H.goodGate d M q W j = true) :
    H.childLoss d M q (unite (H.stretch d M q W i j)) ≤
      ((H.stretch d M q W i j).length:Rat)*ν := by
  rw [← rs_const]
  apply Rat.le_trans (h.loss_union hm q _) (rs_mono _)
  intro A ha
  exact (eligible_properties (w.unmarked A ((w.stretch_sub hj i).incl _ ha))).2.2.2.2
end Line
end ConstrainedForest.Instance.TrailSystem

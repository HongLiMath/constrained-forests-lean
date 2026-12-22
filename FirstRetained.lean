import FirstSuccess
/-! The final first-pass substitutions are genuine refinements, including all branches left unchanged. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
include h hi ht hn

theorem first_retain (hq : q ∈ H.book d) (hs : H.firstSurvives d M N q=true) :
    Layout (fun A => A ∈ q.kids) (Capped q.p 21 (H.smallSquare d M))
      q.top (H.firstFinal d M N q) := by
  rw [firstFinal,if_pos hs]
  simp only [firstSurvives,Bool.and_eq_true,Bool.not_eq_true'] at hs
  have v := h.placed.first_trial h.ready
  obtain ⟨hp,hl,_⟩ := h.placed.coarse.member _ hq
  apply h.placed.first_finish h.ready hl hp (h.placed.first_size hq hs.1)
    (v.start.top _ hq hs.1) (v.start.children _ hq hs.1)
  intro r hr hg
  have hr' : r ∈ H.firstPlan d M q := by rw [firstPlan,if_pos hs.1]; exact hr
  exact Bool.noConfusion (hs.2.symm.trans (h.first_forces_undo hi ht hn hq hs.1 hr' hg))

theorem first_local : H.LocalPlans d M (H.firstFinal d M N) := by
  constructor
  · intro q hq _
    cases he : H.firstSurvives d M N q with
    | true => exact (h.first_retain hi ht hn hq he).change fun _ _ hx => hx.price
    | false =>
      rw [firstFinal,if_neg (by simp [he])]
      exact Refinement.keep (h.placed.coarse.member _ hq).2.1
  · intro q hq _ r hr he
    cases hx : H.firstSurvives d M N q with
    | true => exact ((h.first_retain hi ht hn hq hx).member _ hr).2.2.parent
    | false =>
      rw [firstFinal,if_neg (by simp [hx])] at hr
      exact False.elim (he (congrArg Branch.top (List.mem_singleton.mp hr)))

end Arena
end ConstrainedForest.Instance.TrailSystem

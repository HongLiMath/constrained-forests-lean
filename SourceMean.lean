import PreparedPacking
/-! The mean total price, including the preliminary cost and the incumbent deduction. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h hi hn

theorem source_rates :
    H.Rates d M (H.sourceBook L a) (sourceFlag L a) sourceSlack (2*sourceSlack)
      (H.draws d M L a N) := by
  intro q hq
  apply Tickets.weaken h.placed h.ready (g.source_ticket h hi hn hq)
  simp only [atRate,ite_self]
  exact (show ∀ x : Rat, 0 < x → x ≤ 2*x by intros;grind) _ slack_bounds.2.1

theorem source_mean :
    C+rs (H.sourceBook L a) (fun q =>
      (H.sourceLaw d M L a N q).mean (fun xs => rs xs (Link.ticket H d)))-F ≤ uPower 85*W := by
  have hz := Rat.le_of_lt slack_bounds.2.1
  have hz' := slack_bounds.2.2.2.2.2.1
  have he := g.plan.trial_margin h.placed h.ready (g.source_input h hi) hz Rat.le_refl hz'
  have hh : rs (H.sourceBook L a) (fun q =>
      (H.sourceLaw d M L a N q).mean (fun xs => rs xs (Link.ticket H d))) ≤
      rs (H.sourceBook L a) (fun q =>
        H.envelope d M (sourceFlag L a) q sourceSlack (2*sourceSlack)) := by
    apply rs_mono
    intro q hq
    have hx := g.plan.envelope_bound h.placed h.ready hz Rat.le_refl (g.source_rates h hi hn) hq
    rw [draws,mean_push] at hx
    exact hx
  exact Rat.le_trans ((show ∀ c f x y t : Rat, x ≤ y → c+y-f ≤ t → c+x-f ≤ t
    by intros;grind) _ _ _ _ _ hh he)
    (Rat.mul_le_mul_of_nonneg_right slack_bounds.2.2.2.2.1 (Rat.le_of_lt hi.positive))

#print axioms source_packed
#print axioms source_mean

end Prepared
end ConstrainedForest.Instance.TrailSystem

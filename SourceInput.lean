import UnitPowers
/-! Control of each remaining block and of the global input to the last independent draw. -/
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
include g h hi

theorem source_input : H.TrialInput d M s L W C F sourceSlack := by
  have hv := (h.trial_start hi).1
  have hh : ConstrainedForest.tolerance ≤ ξ :=
    hp_anti (show 220000 ≤ 300*R₀ by decide +kernel)
  have ht := Rat.le_trans hh slack_bounds.1
  refine ⟨g.history,hi.positive,hi.pre,?_,Rat.le_trans hv.root ht,Rat.le_trans hv.overhead ht⟩
  rw [g.base_eq]
  have he := rs_nonneg (f:=Strata.cost (H.market d M))
    (fun _ hq => h.placed.node_cost_nn h.ready h.placed.coarse hq)
  exact (show ∀ e j c g b r t x w : Rat,
    0 ≤ e → e+j+c+g+b ≤ t*w → r ≤ 7*x*w → t*w ≤ x*w →
    r+j+c+g+b ≤ 8*x*w by intros;grind)
    _ _ _ _ _ _ _ _ _ he hv.total g.error (Rat.mul_le_mul_of_nonneg_right hh
      (Rat.le_of_lt hi.positive))

theorem source_top (hq : q ∈ H.sourceBook L a) :
    Strata.excess (H.market d M) q.top ≤ sourceSlack := by
  cases ha : sourceFlag L a q.top with
  | true =>
    obtain ⟨hm,hv⟩ := g.active hq ha
    exact g.plan.start.top _ hm hv
  | false => exact g.plan.region_degree (g.source_input h hi) hq ha

theorem source_bounds (hq : q ∈ H.sourceBook L a) :
    0 ≤ Strata.excess (H.market d M) q.top ∧ Strata.excess (H.market d M) q.top ≤ uPower 90 := by
  obtain ⟨hs,hl,_⟩ := g.plan.legal hq
  exact ⟨excess_nn (h.placed.market_ok h.ready) hs hl.nonempty,
    Rat.le_trans (g.source_top h hi hq) slack_bounds.2.2.2.1⟩

end Prepared
end ConstrainedForest.Instance.TrailSystem

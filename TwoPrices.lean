import SourcePremium
/-! The two price bounds in the prepared hierarchy. Regional costs are kept separate from small excesses. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

theorem before_prices {w x m b c j r e h z : Rat} (hw : 0 < w) (hx : 0 < x)
    (hm : 100*x ≤ m) (hb : c ≤ b) (hc : b ≤ c+61*m*w)
    (hg : gap b w ≤ x*w) (he : c+j=r+e)
    (hr : 2*r ≤ 2*b+h) (hh : h ≤ 7*x*w) (ht : e ≤ z) (hz : z ≤ x*w) :
    j ≤ 62*m*w ∧ gap c w ≤ 62*m*w := by
  have hn := Rat.mul_pos hx hw
  have hy := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hw)
  rw [gap_le] at hg ⊢
  grind

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h hi

theorem two_prices :
    H.Jall d M L a ≤ 62*μ*W ∧ gap (H.Wzero L a) W ≤ 62*μ*W ∧
      H.Jordinary d M L a ≤ H.Jex d M ∧ H.Jex d M ≤ uPower 90*W := by
  have ht := (h.trial_start hi).1
  have he : 0 ≤ H.initError d M :=
    rs_nonneg fun _ hq => h.placed.node_cost_nn h.ready h.placed.coarse hq
  have hh : H.Jex d M ≤ ξ*W ∧ gap (base L) W ≤ ξ*W := by
    rw [g.base_eq]
    exact (show ∀ e j c f b x y : Rat, 0 ≤ e → 0 ≤ j → 0 ≤ c → 0 ≤ f → 0 ≤ b →
      e+j+c+f+b ≤ x → x ≤ y → j ≤ y ∧ b ≤ y by intros;grind) _ _ _ _ _ _ _
      he (h.placed.extra_bound h.ready).1 hi.pre (gap_nonneg _ _) (gap_nonneg _ _) ht.total
      (Rat.mul_le_mul_of_nonneg_right (hp_anti (show 220000 ≤ 300*R₀ by decide +kernel))
        (Rat.le_of_lt hi.positive))
  have hv := before_prices hi.positive xi_pos xi_mu g.ordinary_base.1 g.ordinary_base.2
    hh.2 g.sourceJ_all (g.plan.trial_base_bound h.placed h.ready).1 g.error
    (g.plan.extra_total h.placed h.ready) hh.1
  exact ⟨hv.1,hv.2,g.sourceJ_ordinary h,Rat.le_trans hh.1
    (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans slack_bounds.1 slack_bounds.2.2.2.1)
      (Rat.le_of_lt hi.positive))⟩

#print axioms two_prices

end Prepared
end ConstrainedForest.Instance.TrailSystem

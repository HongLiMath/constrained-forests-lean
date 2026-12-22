import SixfoldBudget
/-! The weighted degree excess after all insertions is bounded by 7 ξ W. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

theorem before_seven {w k x e j c g b : Rat} (hw : 0 < w) (hk : k ≤ x) (hx : 100*x ≤ 1)
    (he : 0 ≤ e) (hj : 0 ≤ j) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (ht : e+j+c+g+gap b w ≤ k*w) : e ≤ x*w ∧ 2*b ≤ 3*w := by
  have hh := Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt hw)
  have hy := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hw)
  have ha := gap_nonneg b w
  have hb := (gap_le (x:=b) (y:=w) (z:=gap b w)).mp Rat.le_refl
  grind

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondPass
variable (z : H.SecondPass d M L a N s W C F)
include z

theorem input_bounds :
    rs L (Strata.cost (H.market d M)) ≤ ξ*W ∧ 2*base L ≤ 3*W := by
  have t := z.round 0 (by decide)
  have h := t.arena
  have hi := t.input
  exact before_seven hi.positive kappa_xi xi_bound
    (rs_nonneg (fun _ hq => h.placed.node_cost_nn h.ready hi.history hq))
    (h.placed.extra_bound h.ready).1 hi.pre (gap_nonneg _ _) hi.total

theorem inserted (hq : q ∈ L) (hr : r ∈ H.secondFinal d M L a N q) (he : r.top ≠ q.top) :
    Strata.excess (H.market d M) r.top ≤ ξ := by
  cases hk : H.secondKeep d M L a N q with
  | true =>
    have hh := z.kept_node hq hk hr
    exact Rat.le_trans (surplus_upper hh.2.1.parent) (height_le _)
  | false =>
    rw [secondFinal,if_neg (by simp [hk])] at hr
    exact False.elim (he (congrArg Branch.top (List.mem_singleton.mp hr)))

theorem final_error :
    rs (H.finalBook d M L a N) (Strata.cost (H.market d M)) ≤ 7*ξ*W := by
  have he := z.final_pass.extra (G:=H.market d M) (Rat.le_of_lt xi_pos)
    (fun _ hq _ hr => z.inserted hq hr)
  have hw := Rat.le_trans (base_bounds z.start.history).2 z.input_bounds.2
  exact Rat.le_trans he (Rat.le_trans (price_add z.input_bounds.1
    (Rat.mul_le_mul_of_nonneg_left hw (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt xi_pos))))
    ((show ∀ x w : Rat, x*w+2*x*(3*w) ≤ 7*x*w by intros;grind) _ _))

#print axioms waiting_bound
#print axioms final_error

end SecondPass
end ConstrainedForest.Instance.TrailSystem

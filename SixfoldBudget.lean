import IdleCredit
/-! Inactive branches, reversions and exceptional tops together have weight at most 61 μ W. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

theorem xi_mu : 100*ξ ≤ μ := by
  have hh := Rat.mul_le_mul_of_nonneg_right (show 100*halfPow 7 ≤ 1 by decide +kernel)
    (Rat.le_of_lt mu_spec.1)
  rw [Rat.mul_assoc,Rat.one_mul,μ,←hp_add] at hh
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 7+64 ≤ 220000 by decide)) (by decide +kernel)) hh

theorem sixfold_rate : 6*waitingRate+secondPower 75 ≤ 61*μ :=
  (show ∀ a b c x y : Rat, a ≤ x → b ≤ x → c ≤ x → 0 < x → 100*x ≤ y →
    6*(4*x+10*y+a+b)+c ≤ 61*y by intros;grind)
    _ _ _ _ _ (hp_anti (show 220000 ≤ 190*R₀ by decide +kernel))
    (hp_anti (show 220000 ≤ 80*R₀ by decide +kernel))
    (hp_anti (show 220000 ≤ 75*(220000+1440) by decide +kernel)) xi_pos xi_mu

theorem sixfold_budget {W : Rat} (hw : 0 < W) :
    waitingRate*W+secondPower 75*W+5*(waitingRate*W) ≤ 61*μ*W :=
  (show ∀ a b c x : Rat, (6*a+b)*x ≤ c*x → a*x+b*x+5*(a*x) ≤ c*x by intros;grind)
    _ _ _ _ (Rat.mul_le_mul_of_nonneg_right sixfold_rate (Rat.le_of_lt hw))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondPass
variable (z : H.SecondPass d M L a N s W C F)
include z

theorem waiting_bound (hb : waitingSum L a ≤ waitingRate*W) :
    waitingSum (H.finalBook d M L a N) (H.isOrdinary d M L a N) ≤ 61*μ*W := by
  rw [waitingSum,finalBook,z.final_pass.sum]
  apply Rat.le_trans (rs_mono (fun _ hq => z.final_credit hq))
  rw [rs_add,rs_add,rs_smul]
  have hh := Rat.le_trans (parentCredit_sum z.start.history a) hb
  exact Rat.le_trans (price_add (price_add hb z.picked_budget)
    (Rat.mul_le_mul_of_nonneg_left hh (by decide +kernel)))
      (sixfold_budget (z.round 0 (by decide)).input.positive)

end SecondPass
end ConstrainedForest.Instance.TrailSystem

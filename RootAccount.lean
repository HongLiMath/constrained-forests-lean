import CoarseBook
/-! Separate the price of the extra table, and account for the
root excess, including a possibly deficient unaugmented root. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata Rounding

theorem root_allowance {r l t c x y z p a b : Rat} (hr : 0 ≤ r)
    (hl : 11000*l ≤ 1) (ht : 0 ≤ t ∧ t ≤ 12*l) (hc : 1 ≤ c)
    (hx : 0 ≤ x ∧ x ≤ 2*p) (hy : 0 ≤ y ∧ y ≤ 2*p)
    (ha : 0 ≤ a ∧ a ≤ 8*c*x) (hb : 0 ≤ b ∧ b ≤ 8*c*y)
    (he : z = (a+x)*t-b*(r-2)) :
    z ≤ 50*c*p := by
  have hn : 0 ≤ c := by grind
  have hp : 0 ≤ p := by grind
  have := Rat.mul_le_mul_of_nonneg_left hx.2 hn
  have := Rat.mul_le_mul_of_nonneg_left hy.2 hn
  have := Rat.mul_le_mul_of_nonneg_right hc hp
  have := Rat.mul_nonneg hb.1 hr
  have := Rat.mul_le_mul_of_nonneg_left (show t ≤ 1 by grind) (show 0 ≤ a+x by grind)
  grind

theorem combine_root {p E t f b r x y z w a g : Rat}
    (he : E ≤ 2*(b+z-x)+(f+p)*t)
    (hi : 2*(b-x)=g-y*(r-2)) (hz : z ≤ w)
    (hr : (f+p)*t-y*(r-2) ≤ a) : E ≤ g + 2*w + a := by grind

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {y : I.Point}

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm

theorem root_allow (hr : H.r₀ ≤ 2+12*lambdaCF) :
    (premium (H.prices d) (H.peakFee d)+H.peakFee d)*H.rootError d M -
    H.allFees d (root H.P d)*(H.r₀-2) ≤ 50*crowded*root H.P d := by
  have hp := h.peak_bounds
  have hn := (root_bounds h.nonneg).1
  have hg := H.rounded_nonneg d hn
  have hw := H.grid_prices d
  exact root_allowance H.r_nonneg lambda_small (h.root_error hm hr) crowded_one
    hp ⟨hg,H.rounded_twice d hn⟩ (hw.premium_bounds hp.1) (hw.premium_bounds hg) rfl

theorem error_basic (hr : H.r₀ ≤ 2+12*lambdaCF) :
    H.initError d M ≤ H.gaps d (H.allFees d) + 2*H.zCost d M +
      50*crowded*root H.P d := by
  have hw := H.grid_prices d
  have he := excess_charge h.initial (h.market_ok hm) (H.coarse_ultra d h.nonneg).nn
    (H.diag_coarse d) hw.premium_zero
    (fun _ hq _ _ ht => hw.premium_jump (h.branch_price h.coarse hq) ht)
  rw [H.market_excess,H.market_quote,h.coarse_premium h.coarse] at he
  exact combine_root he (h.rounded_identity d (H.allFees_zero d))
    (h.z_bounds hm).2.1 (h.root_allow hm hr)

theorem error_estimate (hr : H.r₀ ≤ 2+12*lambdaCF) (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    H.initError d M ≤ 24*gammaCF^89*H.massCost +
      2000000*outerFactor*H.massCost + 50*crowded*root H.P d := by
  have ha : H.gaps d (H.allFees d) ≤ 24*gammaCF^89*H.massCost := by
    exact (show ∀ g G W D : Rat, 0 < g → g*G ≤ 24*D → D ≤ g^90*W → G ≤ 24*g^89*W by
      intro g G W D hg h1 h2
      rw [Rat.pow_succ] at h2
      apply Rat.le_of_mul_le_mul_left _ hg
      grind) _ _ _ _ gamma_pos h.gap_control hb
  have hz := (h.z_bounds hm).2.2
  have ht := h.exterior_cost hb
  exact (show ∀ E G r Z T U A B : Rat, E ≤ G + 2*Z + r → G ≤ A →
      Z ≤ 1000000*T → T ≤ U*B → E ≤ A + 2000000*U*B + r by
      intros; grind) _ _ _ _ _ _ _ _ (h.error_basic hm hr) ha hz ht
end Placed
end Instance.TrailSystem
end ConstrainedForest

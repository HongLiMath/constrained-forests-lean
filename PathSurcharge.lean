import PricedLinks
/-! Bound ordinary price inflation, and the extra charges of physical
paths and of the outer table, before and after any same-price refinement. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata Rounding

theorem lC_pos : 0 < lambdaC := hp_pos _
theorem lC_small : 11000*lambdaC ≤ 1 := Rat.le_trans
  (Rat.mul_le_mul_of_nonneg_left (hp_anti (by decide +kernel : 14 ≤ L₂/2)) (by decide +kernel))
  (by decide +kernel)
theorem lC_scale : 0 ≤ 1+2*lambdaC :=
  (show ∀ a : Rat, 0 < a → 0 ≤ 1+2*a by intros; grind) _ lC_pos

theorem rounding_loss {x p a : Rat} (hx : 0 ≤ x) (hp : p ≤ (1+2*a)*x) (ha : a ≤ lambdaC) :
    p ≤ (1+2*lambdaC)*x := by
  exact Rat.le_trans hp (Rat.mul_le_mul_of_nonneg_right
    ((show ∀ a b : Rat, a ≤ b → 1+2*a ≤ 1+2*b by intros; grind) _ _ ha) hx)

theorem posPart_trim {x y z : Rat} (hx : x ≤ y) (hy : x ≤ z) : posPart (y-z) ≤ y-x :=
  posPart_le (by grind) (by grind)

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
theorem rounding_cost {x : Rat} (hx : 0 ≤ x) : x ≤ H.rounded d x ∧
    H.rounded d x ≤ (1+2*lambdaC)*x := by
  by_cases hz : 0 < x
  · obtain ⟨h1,h2⟩ := H.rounded_bound d hz
    exact ⟨h1,rounding_loss hx h2 (resolution_cost (H.exponent_range d x)).2.1⟩
  · rw [Rat.le_antisymm (Rat.not_lt.mp hz) hx,H.coarse_zero',Rat.mul_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩

variable {H d} {M : Engine I} {y : I.Point} {p : Trail I} {L : Book I.n}
namespace Priced
variable (h : H.Priced d)
include h
theorem value_range (hc : H.Coarse d L) :
    mst H.P d ≤ base L ∧ base L ≤ (1+2*lambdaC)*mst H.P d := by
  rw [h.coarse_base hc,mst,Kruskal.price]
  constructor
  · exact rs_mono (fun _ he => (H.rounding_cost d (fee_nonneg h.nonneg _ he)).1)
  · rw [← rs_smul]
    exact rs_mono (fun _ he => (H.rounding_cost d (fee_nonneg h.nonneg _ he)).2)

theorem extra_path (hp : p ∈ H.G) :
    (Link.path p).extraCost H d ≤ H.excessLength d p := by
  rw [Link.extraCost]
  split
  · rw [Link.premiumCost,Link.path_price]
    exact posPart_trim (h.each p hp).2 (H.rounding_cost d (h.each p hp).1).1
  · exact h.excess_pos hp

theorem gray_path (hp : p ∈ H.G) :
    (Link.path p).grayCost H d ≤ (1+2*lambdaC)*H.omittedFee d p := by
  rw [Link.grayCost,Link.tinted,omittedFee]
  split
  · rw [Rat.mul_zero]; exact Rat.le_refl
  · rw [Link.path_price]
    exact Rat.le_trans (H.rounding_cost d (h.each _ hp).1).2
      (Rat.mul_le_mul_of_nonneg_left (h.each p hp).2 lC_scale)

theorem pays_level {a b : I.Vertex} (ha : H.P a = true) (hb : H.P b = true) :
    H.coarseBott d a b ≤ premium (H.prices d) (H.coarseBott d a b) := by
  have hg := H.grid_prices d
  have hn := (H.coarse_ultra d h.nonneg).nn _ _ ha hb
  by_cases ht : 0 < H.coarseBott d a b
  · have hm : H.coarseBott d a b ∈ H.prices d :=
      price_iff.mpr ⟨a,b,ha,hb,coarse_pos_inv h.nonneg ha hb ht,rfl⟩
    have hw := hg.premium_jump hm ht
    rw [hg.premium_zero] at hw
    exact (show ∀ p a : Rat, 0 ≤ p → 0+2*p ≤ a → p ≤ a by intros; grind) _ _ hn hw
  · exact Rat.le_trans (Rat.not_lt.mp ht) (hg.premium_bounds hn).1
end Priced

namespace Placed
variable (h : H.Placed d y)
include h

theorem funds_nn : 0 ≤ H.allFunds d := by
  apply rs_nonneg
  intro j hj
  exact Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (Rat.add_nonneg (h.foreign_inside_nn j)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (h.price_pos hj))) b_count_nn))

theorem omitted_small (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    H.omittedCost d ≤ wasteFactor*H.massCost :=
  (show ∀ a b c : Rat, 0 ≤ b → a+b ≤ c → a ≤ c by intros; grind) _ _ _ h.funds_nn (h.core_waste hb)

theorem extra_table {e : Leg I.Vertex} (ha : H.P e.x = true) (hb : H.P e.y = true) :
    (Link.table e).extraCost H d ≤ H.weightedDist d e.x e.y := by
  have hn := (H.coarse_ultra d h.nonneg).nn _ _ ha hb
  have hl := h.nonneg _ _ ha hb
  have he := (H.grid_prices d).premium_bounds hn
  rw [weightedDist,Link.extraCost]
  split
  · rw [Link.premiumCost,Link.table_price,Link.length]
    exact (show ∀ a b c : Rat, 0 ≤ a → 0 ≤ b → 0 ≤ c → posPart (a-b) ≤ a+c by
      intros; exact posPart_le (by grind) (by grind)) _ _ _ hl hn he.1
  · exact Rat.add_nonneg hl he.1

end Placed
end Instance.TrailSystem
end ConstrainedForest

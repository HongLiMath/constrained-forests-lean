import PieceFee
/-! Weighted capacity cost of physical fragments in the exterior. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal

theorem bill_fallback {g u p l e : Rat} (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hl : 0 ≤ l) (he : e ≤ u*p) :
    e ≤ 2*g*p+2*u*l+u*p := by
  have := Rat.mul_nonneg hg hp
  have := Rat.mul_nonneg hu hl
  grind

theorem collect_bills {e c g p u l o : Rat} (he : e ≤ 2*g*p+2*u*l+u*o) (hc : 0 ≤ c) :
    c*e ≤ 2*g*(c*p)+2*u*(c*l)+u*(c*o) := by
  have := Rat.mul_le_mul_of_nonneg_left he hc; grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def outerBase := I.copySize*rs H.G (H.outerDue d)
namespace Placed
variable {H d} {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point} (h : H.Placed d y)
include h
theorem green_due (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true) :
    H.outerDue d p ≤ H.armSum d j p := by
  rw [outerDue,fragments,rs_flat,armSum]
  apply rs_mono
  intro q hq
  apply Rat.le_trans (rs_mono (fun a ha => h.exterior_arm hp hq hj hg (h.piece_spec hp hq ha)))
  have hm : ∀ {x y}, x ≤ y → cappedPrice (H.prices d) (H.cutoff d j) x ≤
      cappedPrice (H.prices d) (H.cutoff d j) y :=
    fun hxy => (grid_prices H d).monotone (least_step hxy _).1
  rw [show rs (H.pieces d p q) (fun a => H.armFee d j a.seg) = H.armTile d j q from
    h.pieces_vary hp hq _ hm]
  exact Rat.le_refl

theorem full_due (hp : p ∈ H.G) : H.outerDue d p ≤ densityCap*H.pathCost p := by
  rw [outerDue,← h.parts_length hp,span,parts,rs_map,← rs_smul]
  apply rs_mono
  intro a ha
  obtain ⟨q,hq,he⟩ := h.fragment_spec hp ha
  have hs := h.straight hp hq he.interval
  unfold due; split
  · exact hs.price
  · exact Rat.mul_nonneg (Rat.le_of_lt cap_pos) hs.nn

theorem outer_charge (hp : p ∈ H.G) :
    H.outerDue d p ≤ 2*endFactor*H.pathCost p+2*densityCap*H.excessLength d p+
      densityCap*H.omittedFee d p := by
  rw [omittedFee]
  split
  next he =>
    obtain ⟨j,hj,hg⟩ := List.any_eq_true.mp he
    rw [Rat.mul_zero,Rat.add_zero]
    exact Rat.le_trans (h.green_due hp hj hg) (h.weighted_ends hp hj hg)
  · exact bill_fallback (Rat.le_of_lt endFactor_pos) (Rat.le_of_lt cap_pos)
      (I.trail_nn _ _) (h.excess_pos hp) (h.full_due hp)

theorem outer_base : H.outerBase d ≤ 2*endFactor*H.massCost +
    2*densityCap*H.Dstar d + densityCap*H.omittedCost d := by
  have he := rs_mono (xs:=H.G) (fun _ hp => h.outer_charge hp)
  rw [rs_add,rs_add,rs_smul,rs_smul,rs_smul] at he
  exact Rat.le_trans (collect_bills he (Rat.le_of_lt I.copy_pos))
    (Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr
      (Rat.mul_le_mul_of_nonneg_left h.paid (Rat.mul_nonneg (by decide +kernel)
        (Rat.le_of_lt cap_pos)))))
end Placed
end Instance.TrailSystem
end ConstrainedForest

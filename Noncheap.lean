import AllowedPrice
/-! Prices control the total noncheap capacity and the number of
noncheap auxiliary tree edges. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal

theorem expensive_unit {x p : Rat} (hx : 0 ≤ x) :
    ν*(p*ind (!decide (x ≤ ν*p))) ≤ x := by
  by_cases he : x ≤ ν*p
  · simpa [he] using hx
  · simpa [he] using Rat.le_of_lt (Rat.not_le.mp he)

theorem expensive_weight {x p a : Rat} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    ν*(p*(a*ind (!decide (x ≤ ν*p)))) ≤ a*x := by
  rw [← Rat.mul_assoc p,Rat.mul_comm p a,Rat.mul_assoc a,← Rat.mul_assoc ν,
    Rat.mul_comm ν a,Rat.mul_assoc a]
  exact Rat.mul_le_mul_of_nonneg_left (expensive_unit hx) ha

theorem expensive_div {b x y w : Rat} (hx : ν*x ≤ y) (hy : y ≤ b*bOne*w)
    : x ≤ b*sparseRate*w := by
  apply Rat.le_of_mul_le_mul_left _ nu_pos
  rw [← Rat.mul_assoc,← Rat.mul_assoc,Rat.mul_comm ν b,Rat.mul_assoc b,sparse_product]
  exact Rat.le_trans hx hy

theorem selection_arith {w b v x y z : Rat} (hw : 0 < w) (hb : 0 < b) (hv : 100*b ≤ v)
    (hx : x ≤ 11*b*w) (hy : y ≤ 3*w) (hz : z ≤ x+v*y) : z ≤ 4*v*w := by
  have := Rat.mul_nonneg (Rat.le_of_lt hb) (Rat.le_of_lt hw)
  have := Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt hw)
  have := Rat.mul_le_mul_of_nonneg_left hy (show 0 ≤ v by grind)
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
def dearMass := H.localSpend d M q (fun e => ind (!H.cheap d q e))
def dearCount := rs (H.auxTree d M q) fun e => ind (!H.cheap d q e)
def dearCapacity := rs (H.book d) (fun r => r.p*H.dearMass d M r)
def dearNumber := rs (H.book d) (fun r => r.p*H.dearCount d M r)
variable {H d M q} {s : I.Site} {W C F T : Rat} {S : Choice I}

theorem Priced.dear_tree (h : H.Priced d) (M : Engine I) :
    ν*H.dearNumber d M ≤ H.treeTotal d M := by
  rw [dearNumber,← rs_smul]
  apply rs_mono
  intro q hq
  rw [dearCount,← rs_smul,← rs_smul]
  exact rs_mono fun i _ => expensive_unit (h.aux_nn hq i)

theorem Placed.dear_mass {y : I.Point} (h : H.Placed d y) (hm : H.Ready M) :
    ν*H.dearCapacity d M ≤ H.auxTotal d M := by
  rw [dearCapacity,← rs_smul]
  apply rs_mono
  intro q hq
  rw [dearMass,localSpend,← rs_smul,← rs_smul]
  exact rs_mono fun i hi => expensive_weight (h.aux_nn hq i) (h.local_rate_nn hm q _ hi)

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include h hi
theorem dear_budget :
    H.dearCapacity d M ≤ 10*sparseRate*W ∧ H.dearNumber d M ≤ 11*sparseRate*W :=
  ⟨expensive_div (h.placed.dear_mass h.ready) (h.aux_budget hi).2.1,
   expensive_div (h.placed.dear_tree M) (h.aux_budget hi).2.2⟩

theorem selection_budget (hs : H.Acceptable d M S) : H.selectionPrice d S ≤ 4*ν*W :=
  selection_arith hi.positive bOne_pos bOne_small (h.aux_budget hi).2.2 hi.weight
    (hs.price h.placed.toPriced)
end Arena
end Instance.TrailSystem
end ConstrainedForest

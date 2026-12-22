import InitialCredit
/-! The first two rows of the large-merger estimates, before
any matching or chain selection. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
def ν := halfPow (100*(220000+1440)*4)
def sparseRate := halfPow (100*(220000+1440)*196)
theorem nu_eq : ν = κ^4 := hp_mul _ _
theorem sparse_eq : sparseRate = κ^196 := hp_mul _ _
theorem sparse_product : ν*sparseRate = bOne := by
  unfold ν sparseRate bOne
  rw [← hp_add]
  rfl
theorem nu_pos : 0 < ν := hp_pos _
theorem nu_small : 100*ν ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 7 ≤ 100*(220000+1440)*4 by decide +kernel))
      (by decide +kernel : (0:Rat) ≤ 100)) (by decide +kernel)
theorem sparse_pos : 0 < sparseRate := hp_pos _
theorem sparse_small : 100*sparseRate ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 7 ≤ 100*(220000+1440)*196 by decide +kernel))
      (by decide +kernel : (0:Rat) ≤ 100)) (by decide +kernel)
theorem bOne_small : 100*bOne ≤ ν := by
  have hh := Rat.mul_le_mul_of_nonneg_left sparse_small (Rat.le_of_lt nu_pos)
  rw [Rat.mul_one,Rat.mul_comm (100:Rat),← Rat.mul_assoc,sparse_product,Rat.mul_comm] at hh
  exact hh

theorem aux_arith {w t b m e c a j d r z : Rat}
    (hw : 0 < w) (hb : 0 < b) (ht : t ≤ b)
    (hc : c ≤ 3*b*w) (hd : d ≤ 2*c+m)
    (hm : m ≤ e) (he : e ≤ t*w) (hj : j+r ≤ t*w)
    (ha : a ≤ j+d+r) (hz : z ≤ a+m) :
    d ≤ 7*b*w ∧ a ≤ 10*b*w ∧ z ≤ 11*b*w := by
  have := Rat.mul_nonneg (Rat.le_of_lt hb) (Rat.le_of_lt hw)
  have := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt hw)
  grind

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {s : I.Site} {W C F T : Rat}
theorem Arena.aux_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) :
    H.bigDegree d M ≤ 7*bOne*W ∧ H.auxTotal d M ≤ 10*bOne*W ∧
    H.treeTotal d M ≤ 11*bOne*W :=
  aux_arith hi.positive bOne_pos tolerance_bOne (hi.count_bound h.placed.toPriced)
    (h.placed.big_degree h.ready) (h.placed.excess_account h.ready).2
    (h.credit hi).error (h.credit hi).edge (h.placed.aux_mass_bound h.ready)
    (h.placed.total_tree_bound h.ready)
end Instance.TrailSystem
end ConstrainedForest
#print axioms ConstrainedForest.Instance.TrailSystem.Arena.aux_budget

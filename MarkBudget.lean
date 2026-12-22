import MarkBounds
/-! Quantitative costs of the marks that precede matching. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
theorem sparse_square : 100*sparseRate ≤ ν*ν := by
  unfold ν sparseRate
  rw [← hp_add]
  have ht := hp_anti (show 7+(100*(220000+1440)*4+100*(220000+1440)*4)
      ≤ 100*(220000+1440)*196 by decide +kernel)
  rw [hp_add] at ht
  have hx := Rat.mul_le_mul_of_nonneg_left ht (by decide +kernel : (0:Rat) ≤ 100)
  rw [← Rat.mul_assoc] at hx
  apply Rat.le_trans hx
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (by decide +kernel : 100*halfPow 7 ≤ 1) (Rat.le_of_lt (hp_pos _)))
    (by rw [Rat.one_mul]; exact Rat.le_refl)

theorem mark_arith {w t a b v y i l z d o c m g : Rat}
    (hw : 0 < w) (ht : t ≤ b) (hb : b ≤ a) (hv : 0 < v)
    (ha : 100*a ≤ v*v) (hu : 100*v ≤ 1)
    (hi : i ≤ t*w) (hl : l ≤ 27*a*w) (hy : v*y ≤ i+l)
    (hd : d ≤ 11*a*w) (ho : o ≤ 10*v*w) (hc : c ≤ 3*b*w)
    (hm : m ≤ o+2*d+c+y) (hg : g ≤ 2*m+i) (hz : z ≤ 3*w) :
    y ≤ v*w ∧ m ≤ 20*v*w ∧ g ≤ 41*v*w ∧
      m+3/2*v*z+g/2 ≤ 50*v*w := by
  have hw' := Rat.le_of_lt hw
  have hv' := Rat.le_of_lt hv
  have := Rat.mul_le_mul_of_nonneg_right ht hw'
  have := Rat.mul_le_mul_of_nonneg_right hb hw'
  have := Rat.mul_le_mul_of_nonneg_right ha hw'
  have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right hu hv') hw'
  have := Rat.mul_le_mul_of_nonneg_left hz hv'
  have := Rat.mul_nonneg hv' hw'
  have := Rat.mul_nonneg (Rat.mul_nonneg hv' hv') hw'
  have h1 : y ≤ v*w := Rat.le_of_mul_le_mul_left (by grind) hv
  have := twice_half g
  have hh : 2*(3/2*v*z) = 3*(v*z) := by
    rw [← Rat.mul_assoc,← Rat.mul_assoc,twice_half,Rat.mul_assoc]
  grind

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {s : I.Site} {W C F T : Rat} {y : I.Point} {S : Choice I}

theorem Placed.depletion_sum (h : H.Placed d y) (hm : H.Ready M) :
    ν*H.largeSum d (H.depletion d M) ≤ H.initError d M + H.bigLoss d M := by
  rw [← largeSum_mul]
  have hh := h.large_mono (f:=fun q => ν*H.depletion d M q)
    (g:=fun q => income (H.market d M) q + rs q.kids (H.childLoss d M q))
    (fun _ hq _ => h.depletion_local hm hq)
  rw [largeSum_add] at hh
  exact Rat.le_trans hh (price_add (h.large_income hm) Rat.le_refl)
theorem Placed.mark_degree_sum (h : H.Placed d y) (hm : H.Ready M) (xs : List (Link I)) :
    H.largeSum d (H.blockDegree d M xs) ≤
      2*H.largeSum d (H.blockCount d M xs)+H.initError d M := by
  have hh := h.large_mono (f:=H.blockDegree d M xs)
    (g:=fun q => 2*H.blockCount d M xs q+income (H.market d M) q)
    (fun _ hq _ => h.mark_degree_local hm hq xs)
  rw [largeSum_add,largeSum_mul] at hh
  exact Rat.le_trans hh (price_add Rat.le_refl (h.large_income hm))

theorem Arena.mark_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hs : H.Acceptable d M S) :
    let xs := H.allChosen d S
    let count := H.largeSum d (H.blockCount d M xs)
    let deg := H.largeSum d (H.blockDegree d M xs)
    H.largeSum d (H.depletion d M) ≤ ν*W ∧ count ≤ 20*ν*W ∧ deg ≤ 41*ν*W ∧
    count + 3/2*ν*rs (H.book d) Branch.weight + deg/2 ≤ 50*ν*W :=
  mark_arith hi.positive tolerance_bOne bOne_sparse nu_pos sparse_square nu_small
    (h.credit hi).error (h.loss_budget hi) (h.placed.depletion_sum h.ready)
    (h.dear_budget hi).2 (h.occupation_budget hi hs) (hi.count_bound h.placed.toPriced)
    (h.placed.marks_sum M (H.allChosen d S)) (h.placed.mark_degree_sum h.ready _) hi.weight
end Instance.TrailSystem
end ConstrainedForest

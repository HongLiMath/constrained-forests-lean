import LargeMarks
/-! Counting each mark by a witness to an exclusion. The same
child may be excluded for several reasons. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal BSet
theorem four_marks (a b c d : Bool) :
    ind (a || b || c || d) ≤ ind a + ind b + ind c + ind d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem deplete_unit {x y v : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    v*ind (decide (v < x) || decide (v < y)) ≤ x+y := by
  by_cases h1 : v < x
  · simp [h1]; grind
  · by_cases h2 : v < y <;> simp [h1,h2] <;> grind

theorem marked_unit {x : Rat} (hx : 0 ≤ x-2) (b : Bool) :
    ind b*x ≤ 2*ind b+(x-2) := by
  cases b <;> simp <;> grind

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {y : I.Point} {A : I.Cut}

theorem Priced.marks_local (h : H.Priced d) (hq : q ∈ H.book d) (M : Engine I)
    (xs : List (Link I)) : H.blockCount d M xs q ≤
    occupied xs q + 2*H.dearCount d M q + 1 + H.depletion d M q := by
  have hu := h.dear_hits hq M
  have he := (h.coarse.member q hq).2.1.first_count
  have ht : H.blockCount d M xs q ≤ occupied xs q +
      rs q.kids (fun A => ind (H.atDear d M q A)) +
      rs q.kids (fun A => ind (decide (Near.same A q.firstKid))) +
      H.depletion d M q := by
    rw [occupied,depletion,← rs_add,← rs_add,← rs_add]
    exact rs_mono fun _ _ => four_marks _ _ _ _
  rw [he] at ht
  exact Rat.le_trans ht
    (price_add (price_add (price_add Rat.le_refl hu) Rat.le_refl) Rat.le_refl)

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
include h hm hq
theorem kid_nonneg (ha : A ∈ q.kids) :
    0 ≤ Strata.excess (H.market d M) A := by
  obtain ⟨hs,hl,_⟩ := h.coarse.member _ hq
  exact excess_nn (h.market_ok hm) (sub_trans (hl.below _ ha) hs) (hl.live _ ha)

theorem depletion_local :
    ν*H.depletion d M q ≤ income (H.market d M) q + rs q.kids (H.childLoss d M q) := by
  rw [depletion,income,← rs_smul,← rs_add]
  exact rs_mono fun A ha => deplete_unit (h.kid_nonneg hm hq ha) (h.loss_positive hm q A)

theorem mark_degree_local (xs : List (Link I)) :
    H.blockDegree d M xs q ≤ 2*H.blockCount d M xs q + income (H.market d M) q := by
  rw [blockCount,income,← rs_smul,← rs_add]
  exact rs_mono fun _ ha => marked_unit (h.kid_nonneg hm hq ha) _
end Placed

namespace Priced
variable (h : H.Priced d)
include h
theorem marks_sum (M : Engine I) (xs : List (Link I)) :
    H.largeSum d (H.blockCount d M xs) ≤
    H.occupationBill d xs + 2*H.dearNumber d M + H.bigCount d + H.largeSum d (H.depletion d M) := by
  have hh := h.large_mono (f:=H.blockCount d M xs)
    (g:=fun q => occupied xs q+2*H.dearCount d M q+1+H.depletion d M q)
    (fun q hq _ => h.marks_local hq M xs)
  rw [largeSum_add,largeSum_add,largeSum_add,largeSum_mul,largeSum_unit] at hh
  exact Rat.le_trans hh (price_add (price_add (price_add Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_left (h.large_dear M) (by decide +kernel)))
      Rat.le_refl) Rat.le_refl)
end Priced
end Instance.TrailSystem
end ConstrainedForest

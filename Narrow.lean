import Height
/-! Consequences of near equality, kept symbolic at the paper's scale. -/
set_option autoImplicit false
namespace ConstrainedForest

theorem gain_tiny : 10000*gain ≤ lambdaCF*lambdaCF := by
  have he := hp_anti (show 14+(lamExp+lamExp) ≤ gExp by decide +kernel)
  rw [hp_add,hp_add] at he
  have hc : 10000*halfPow 14 ≤ 1 := by decide +kernel
  have ht := Rat.mul_le_mul_of_nonneg_right hc
    (Rat.mul_nonneg (Rat.le_of_lt lambda_pos) (Rat.le_of_lt lambda_pos))
  rw [Rat.one_mul,Rat.mul_assoc] at ht
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left he (by decide +kernel : (0:Rat) ≤ 10000)) ht

theorem near_calc {l g Y C S E T : Rat} (hl : 0 < l) (hs : 11000*l ≤ 1) (hg : 0 < g)
    (ht : 10000*g ≤ l*l) (hy : 0 < Y)
    (he : 0 ≤ E) (hsl : 0 ≤ S) (h1 : E+S ≤ 3*g*Y)
    (h2 : l*(2*Y-C) ≤ 12*g*Y) (h3 : C ≤ 2*Y-2*T) :
    0 < l*Y ∧ 1000*S ≤ l*(l*Y) ∧ E ≤ l*Y ∧ T ≤ l*Y ∧ 2*Y-C ≤ l*Y := by
  have hp := Rat.mul_pos hl hy
  have h0 := Rat.mul_pos hg hy
  have h4 := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt hy)
  have h5 := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt hp)
  have h6 : 2*Y-C ≤ l*Y := by
    apply Rat.le_of_mul_le_mul_left _ hl
    grind
  grind

namespace Instance.Site
variable {I : Instance} (w : I.Site)
def allowance := lambdaCF*w.Y

structure Narrow : Prop extends w.Good where
  positive : 0 < w.Y
  budget : 0 < w.allowance
  tiny : 1000*w.slack ≤ lambdaCF*w.allowance
  excess_le : w.excess ≤ w.allowance
  time_le : w.totalTime ≤ w.allowance

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem narrow {xs : List I.Edges} (hc : w.Close xs) :
    w.Narrow ∧ 2*w.Y-w.C xs ≤ w.allowance := by
  have hy : 0 < w.Y := hc.positive
  obtain ⟨hp,hs,he,ht,hc'⟩ := near_calc (C:=w.C xs) (T:=w.totalTime)
    lambda_pos lambda_small gain_bounds.1 gain_tiny hy h.excess_nonneg h.slack_nonneg
    hc.smallSlack hc.smallCost (h.winner_spec xs).2.2.1
  exact ⟨⟨h,hy,hp,hs,he,ht⟩,hc'⟩
end Good

theorem budget_calc {l S K : Rat} (hl : 0 < l) (hs : 11000*l ≤ 1) (hk : 0 < K)
    (he : 0 ≤ S) (ht : 1000*S ≤ l*K) :
    S ≤ K ∧ 300*S < K ∧ S < l*K ∧ S + l*(300*S) < l*K := by
  have hp := Rat.mul_pos hl hk
  have h1 := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt hk)
  have h2 := Rat.mul_le_mul_of_nonneg_right hs he
  grind

namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h
theorem bounds : w.slack ≤ w.allowance ∧ 300*w.slack < w.allowance ∧
    w.slack < lambdaCF*w.allowance ∧ w.slack + lambdaCF*(300*w.slack) < lambdaCF*w.allowance :=
  budget_calc lambda_pos lambda_small h.budget h.toGood.slack_nonneg h.tiny
end Narrow
end Instance.Site
end ConstrainedForest

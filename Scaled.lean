import CoreStrip
/-! Scaling the core capacities, with strip distances kept unchanged. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
theorem factor_pos {t : Rat} (ht : 0 < t) : 0 < 2/t := by
  have hh : 2/t*t = 2 := Rat.div_mul_cancel (by grind)
  apply Rat.not_le.mp
  intro h
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt ht)
  grind

theorem scale_outside {l r : Rat} (hl : 0 < l) (hu : 11000*l ≤ 1) (hr : r ≤ 2+7*l) :
    2/(2-l)*r ≤ 2+12*l := by
  have ht : 0 < 2-l := by grind
  have hh : 2/(2-l)*(2-l) = 2 := Rat.div_mul_cancel (by grind)
  have := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt hl)
  apply Rat.le_of_mul_le_mul_right _ ht
  rw [Rat.mul_assoc,Rat.mul_comm r,← Rat.mul_assoc,hh]
  grind

theorem scale_cost {l c y : Rat} (hl : 0 < l) (hu : 11000*l ≤ 1) (hy : 0 < y)
    (hc : c ≤ (2+100*l)*y) : 2/(2-l)*c ≤ (2+110*l)*y := by
  have ht : 0 < 2-l := by grind
  have hh : 2/(2-l)*(2-l) = 2 := Rat.div_mul_cancel (by grind)
  have hx := Rat.mul_pos hl hy
  have := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt hx)
  apply Rat.le_of_mul_le_mul_right _ ht
  rw [Rat.mul_assoc,Rat.mul_comm c,← Rat.mul_assoc,hh]
  grind

namespace Instance
variable (I : Instance)

theorem inner_sub {U V : I.Cut} (hs : sub U V) : sub (I.inner U) (I.inner V) := by
  intro e he
  obtain ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp he
  exact (Bool.and_eq_true _ _).mpr ⟨hs _ hl,hs _ hr⟩

theorem cost_inside_sub {y : I.Point} {U V : I.Cut} (hn : ∀ e, 0 ≤ y e) (hs : sub U V) :
    I.internalCost U y ≤ I.internalCost V y := by
  apply rs_mono
  intro e _
  have hp := Rat.mul_nonneg (I.nonneg e) (hn e)
  have he := I.inner_sub hs e
  split <;> split <;> grind

theorem scalar_cost (a : Rat) (y : I.Point) (U : I.Cut) :
    I.internalCost U (fun e => a*y e) = a*I.internalCost U y := by
  unfold internalCost
  rw [← rs_smul]
  apply rs_congr
  intro e _
  split <;> grind

theorem scalar_cap (a : Rat) (y : I.Point) (X : I.Cut) :
    I.capY (fun e => a*y e) X = a*I.capY y X := by
  rw [I.capY_sum,I.capY_sum,← rs_smul]
  exact rs_congr (fun _ _ => Rat.mul_assoc ..)

namespace Site
variable {I : Instance} (w : I.Site)
def scaled : I.Point := fun e => 2/thresholdCF*w.y e
def outerCap (v : I.Vertex) (cut : I.PinCut) := I.capY w.scaled (w.core v cut)
def W (v : I.Vertex) (cut : I.PinCut) := I.internalCost (w.core v cut) w.scaled

namespace Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut}
  (h : w.Focus v b) (hm : I.MinPins w.y cut)
include h

theorem scaled_nonneg (e : Fin I.m) : 0 ≤ w.scaled e :=
  Rat.mul_nonneg (Rat.le_of_lt (factor_pos threshold_bounds.1)) (h.toGood.nonneg e)

include hm
theorem scaled_cap : w.outerCap v cut ≤ 2+12*lambdaCF := by
  unfold outerCap scaled
  rw [I.scalar_cap]
  exact scale_outside lambda_pos lambda_small (h.core_cap hm)

theorem scaled_price : w.W v cut ≤ (2+110*lambdaCF)*w.Ypart v := by
  unfold W scaled
  rw [I.scalar_cost]
  exact scale_cost lambda_pos lambda_small h.growth
    (Rat.le_trans (I.cost_inside_sub h.toGood.nonneg (w.core_spec hm v).inside) h.bounds.2.2.2)

theorem scaled_split {X : I.Cut} (hs : w.StripSplit v X) :
    2 ≤ I.capY w.scaled (cap (w.core v cut) X) := by
  unfold scaled
  rw [I.scalar_cap]
  have he : 2/thresholdCF*thresholdCF = 2 :=
    Rat.div_mul_cancel (Rat.ne_of_gt threshold_bounds.1)
  have hc := Rat.mul_le_mul_of_nonneg_left (h.core_split hm hs)
    (Rat.le_of_lt (factor_pos threshold_bounds.1))
  rw [he] at hc
  exact hc

omit h in
theorem enclosing {X : I.Cut} (hs : sub (w.localTerm v) X) :
    w.outerCap v cut ≤ I.capY w.scaled (cap (w.core v cut) X) := by
  have hk := w.core_spec hm v
  unfold outerCap scaled
  rw [I.scalar_cap,I.scalar_cap]
  exact Rat.mul_le_mul_of_nonneg_left (hk.minimum _
    (fun u hu => (Bool.and_eq_true _ _).mpr ⟨hk.contains u hu,hs u hu⟩)
    (sub_trans (cap_left _ _) hk.inside)) (Rat.le_of_lt (factor_pos threshold_bounds.1))
end Focus
end Site
end Instance
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Focus.scaled_price

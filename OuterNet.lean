import HookBudget
/-! The weighted exterior graph. Its physical edges are charged by
the density integral. A port is allowed the global density bound. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding

def outerFactor := halfPow B₀
theorem outerFactor_pos : 0 < outerFactor := hp_pos _
theorem waste_absorb : densityCap*wasteFactor ≤ endFactor := by
  rw [densityCap,wasteFactor,endFactor,← twoZ_half,← twoZ_half,← twoZ_add]
  exact twoZ_mono (by decide +kernel)

theorem end_absorb : 8*endFactor ≤ outerFactor := by
  rw [← show twoZ 3 = 8 by decide +kernel,endFactor,outerFactor,← twoZ_half,
    ← twoZ_half,← twoZ_add]
  exact twoZ_mono (by decide +kernel)
theorem gamma_waste : gammaCF^90 ≤ wasteFactor :=
  Rat.le_trans (gamma_power_le (by decide +kernel)) (hp_anti (by decide +kernel : 70*L₂ ≤ gamExp))

theorem outside_arith {U W D A B F X E g z o : Rat}
    (hw : 0 ≤ W) (hu : 0 < U) (hg : 0 < g) (ha : X ≤ 2*g*W+2*U*D+U*A)
    (hb : B ≤ F) (hd : D ≤ z*W) (he : A+F ≤ z*W) (ht : U*z ≤ g)
    (hf : 8*g ≤ o) (hx : E = X+U*B) : E ≤ o*W := by
  have := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt hu)
  have := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt hu)
  have := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hu)
  have := Rat.mul_le_mul_of_nonneg_right ht hw
  have := Rat.mul_le_mul_of_nonneg_right hf hw
  have := Rat.mul_nonneg (Rat.le_of_lt hg) hw
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def outerEdge (a : Fragment I) : LineSeg I :=
  ⟨a.seg.x,a.seg.y,H.pieceFee d a.seg⟩
def outside (p : Trail I) := ((H.fragments d p).filter fun a => decide (a.side = none)).map
  (H.outerEdge d)
def exterior := H.G.flatMap (H.outside d) ++
    inflate densityCap ((H.groups d).flatMap (H.hooks d true))
def networkCost (I : Instance) (xs : Lines I) := I.copySize * span xs

theorem outside_span (p : Trail I) : span (H.outside d p) = H.outerDue d p := by
  rw [outside,span,rs_map,rs_filter,outerDue]
  apply rs_congr
  intro a _
  by_cases he : a.side = none <;> simp [due,he,outerEdge]

theorem exterior_identity :
    networkCost I (H.exterior d) =
    H.outerBase d + densityCap*(I.copySize * span ((H.groups d).flatMap (H.hooks d true))) := by
  rw [networkCost,exterior,span_append,span_inflate,span_flat,rs_congr (fun p _ => H.outside_span d p),
    Rat.mul_add,← Rat.mul_assoc I.copySize densityCap,Rat.mul_comm I.copySize densityCap,
    Rat.mul_assoc,outerBase]

namespace Placed
variable {H d} {y : I.Point} (h : H.Placed d y)
include h
theorem exterior_cost (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    networkCost I (H.exterior d) ≤ outerFactor*H.massCost :=
  outside_arith mass_nn cap_pos endFactor_pos h.outer_base h.total_hooks
    (Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right gamma_waste mass_nn))
    (h.core_waste hb) waste_absorb end_absorb (H.exterior_identity d)
end Placed
end Instance.TrailSystem

namespace Instance.Site.Focus
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : Off.SplitOne}
theorem exterior_cost (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader s)
    (hi : w.Listed v b) :
    TrailSystem.networkCost I ((w.trails v cut s).exterior (w.nowD v)) ≤ outerFactor*w.W v cut := by
  have hh := (h.placed hm hs).exterior_cost (h.Dstar_bound hm hs hi)
  rwa [h.trails_cost hs cut] at hh
end Instance.Site.Focus
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Focus.exterior_cost

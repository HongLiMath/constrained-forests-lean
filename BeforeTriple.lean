import TrailPrice
/-! Bounds immediately before the three-terminal purchases. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
structure InitialTree (l Y W L p F T : Rat) : Prop where
  large : (2-101*l)*Y ≤ W
  positive : 0 < W
  smaller : Y ≤ W
  initial : F ≤ L
  gap : L-F ≤ 211*l*Y
  near : W-L ≤ 210*l*Y
  close : L-W ≤ l*Y
  remaining : p+T ≤ 100*l*Y
  treepos : Y ≤ L

theorem first_tree {l Y W L p F T m : Rat} (hl : 0 < l) (ht : 11000*l ≤ 1)
    (hy : 0 < Y) (hw : W ≤ (2+110*l)*Y) (hF : 2*Y-F ≤ 100*l*Y)
    (hL : F ≤ L) (hp : p ≤ m) (hm : m+T ≤ 100*l*Y) (hT : 0 ≤ T)
    (hW : L - 6*l*p ≤ W) : InitialTree l Y W L p F T := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt hy)
  have h₂ := Rat.mul_pos hl hy
  have h₃ := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt h₂)
  have h₄ := Rat.mul_le_mul_of_nonneg_left (show p ≤ 100*l*Y by grind) (Rat.le_of_lt hl)
  constructor <;> grind

namespace Instance.Site
variable {I : Instance} (w : I.Site)
def initialTree (v : I.Vertex) := (w.space v).trial (w.space v).original BSet.nil
def L (v : I.Vertex) := mst (w.localTerm v) (w.space v).original.d
def peak (v : I.Vertex) := root (w.localTerm v) (w.space v).original.d
namespace Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : Off.SplitOne}
  (h : w.Focus v b)
include h
theorem before (hm : I.MinPins w.y cut) (hs : Off.Mader s) (hi : w.initialTree v ∈ b.trials) :
    InitialTree lambdaCF (w.Ypart v) (w.W v cut) (w.L v) (w.peak v)
      (w.incumbent v b) (w.Tpart v) :=
  first_tree lambda_pos lambda_small h.growth (h.scaled_price hm) h.bounds.1 (h.mst_lower hi)
    (h.max_edge ((w.space v).init h.space_ok)) h.bounds.2.2.1 (h.toGood.time_part_nonneg v)
    (h.price_lower hm hs ((w.space v).init h.space_ok))
end Focus
end Instance.Site
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Focus.before

import ColorCharges
/-! Return to capacities of the original graph, keeping exactly one
copy of the exterior loss. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Off Paint Kruskal
variable {I : Instance} {H : I.TrailSystem} {s : I.Site} (hs : s.Good)
    (hr : Reduction (I.copyGraph H.K s.y) H.G (marked H.P))
include hs hr
theorem original_sum (f : I.Point) : I.copySize*rs H.G (Wire.value f) =
    rs (List.finRange I.m) (fun e => s.scaled e * f e) := by
  rw [hr.costs,I.graph_sum,← rs_smul]
  apply rs_congr
  intro e _
  rw [← Rat.mul_assoc,I.copy_exact hs]
  simp [Wire.value,atom]

theorem loss_identity :
    I.copySize * rs H.G (Palette.leakage H) = I.capY s.scaled H.K - H.r₀ := by
  unfold Palette.leakage
  rw [rs_sub,show ∀ a b c : Rat, a*(b-c) = a*b-a*c by intros; grind]
  have he := original_sum hs hr (I.outsideBit H.K)
  simp only [outside_bit] at he
  rw [I.capY_sum]
  exact congrArg (· - H.r₀) he
end ConstrainedForest.Instance.TrailSystem

namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Off Kruskal
variable {I : Instance} {β : Type} (A : Palette I β) (H : I.TrailSystem)
    (d : Table I.n) (o : β) (w : β → β → Rat)
def estimate := I.copySize * rs H.G (A.forecast H d o w)
def measured := I.copySize * rs H.G (A.response H d o w)
def prescribed := I.copySize * rs H.G (A.target o w)
def actual (y : I.Point) := rs (List.finRange I.m)
  (fun e => y e*I.feeOn H.K (A.base H d) o w e)
def original (v : I.Vertex) := shade (A.base H d) o (I.portNode H.K v)
theorem actual_eq (y : I.Point) :
    A.actual H d o w y = rs (List.finRange I.m)
      (fun e => y e*w (A.original H d o (I.left e)) (A.original H d o (I.right e))) := rfl
variable {A H d w} {s : I.Site} {y : I.Point}
theorem Fits.original (h : A.Fits H d w) (hc : H.Placed d y)
    {a : I.Vertex} (ha : H.P a = true) : A.original H d o a = A.terminal a := by
  rw [Palette.original,portNode,if_pos (hc.contained a ha)]
  exact h.terminal hc ha
theorem beyond {a : I.Vertex} (ha : H.K a = false) (A : Palette I β) (d : Table I.n) :
    A.original H d o a = o := by rw [original,portNode,if_neg (by simp [ha])]; rfl

variable (hs : s.Good) (hr : Reduction (I.copyGraph H.K s.y) H.G (marked H.P))
    (hc : H.Placed d s.y)
include hs hr hc
theorem to_original (A : Palette I β) (hw : Charge w) :
    A.actual H d o w s.scaled ≤ A.measured H d o w := by
  rw [actual,← original_sum hs hr]
  exact Rat.mul_le_mul_of_nonneg_left (rs_mono (fun _ hp => suppressed o hc hp A hw))
    (Rat.le_of_lt I.copy_pos)

variable [DecidableEq β]
theorem Fits.comparison (h : A.Fits H d w) (hw : Test w) :
    A.measured H d o w ≤ A.estimate H d o w + 5*A.error H d + (I.capY s.scaled H.K-H.r₀) := by
  have hh := rs_mono (xs:=H.G) (fun _ hp => h.signed o hc hp hw)
  rw [rs_add,rs_add,rs_add,rs_smul,rs_smul,Rat.add_assoc (rs H.G (A.forecast H d o w))] at hh
  have ht := Rat.mul_le_mul_of_nonneg_left hh (Rat.le_of_lt I.copy_pos)
  rw [Rat.mul_add,Rat.mul_add,loss_identity hs hr] at ht
  exact Rat.le_trans ht (Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr (A.budget H d)))
end ConstrainedForest.Instance.TrailSystem.Palette

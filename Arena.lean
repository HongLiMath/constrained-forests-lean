import PhysicalLift
/-! Interface from a focused strip to the row tests constructed from
colorings. Every hypothesis here is inherited from the strip or the external solvers. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet Paint Off Kruskal
variable {I : Instance}

def Tested (I : Instance) (y : I.Point) (rows : List I.TestRow) :=
  ∀ r ∈ rows, 2*(r.val.rhs:Rat) ≤ r.val.dot y

theorem Tested.sub {y : I.Point} {xs ys : List I.TestRow} (h : I.Tested y xs)
    (hs : ∀ x ∈ ys, x ∈ xs) : I.Tested y ys := fun x hx => h x (hs x hx)
theorem Tested.scaled {s : I.Site} {rows : List I.TestRow}
    (h : I.Tested s.y rows) : I.Tested s.scaled rows := by
  intro r hr
  have hr' : 2*(r.val.rhs:Rat) ≤ r.val.dot s.y := h _ hr
  have he : r.val.dot s.scaled = 2/thresholdCF * r.val.dot s.y := by
    change rs (List.finRange I.m) (fun e => 2/thresholdCF*s.y e*(r.val.coeff e:Rat)) =
      2/thresholdCF * rs (List.finRange I.m) (fun e => s.y e*(r.val.coeff e:Rat))
    rw [← rs_smul]
    exact rs_congr (fun _ _ => Rat.mul_assoc _ _ _)
  rw [he]
  exact (show ∀ a b t : Rat, 0 < t → t ≤ 2 → 0 ≤ a → a ≤ b → a ≤ 2/t*b by
    intro a b t ht hl ha hh
    have hu : 2/t*t=2 := Rat.div_mul_cancel (Rat.ne_of_gt ht)
    apply Rat.le_of_mul_le_mul_right _ ht
    rw [Rat.mul_assoc,Rat.mul_comm b,← Rat.mul_assoc,hu]
    have := Rat.mul_le_mul_of_nonneg_left hl ha
    grind) _ _ _ threshold_bounds.1 threshold_bounds.2
      (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg) hr'

namespace TrailSystem
structure Arena (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (s : I.Site) : Prop where
  good : s.Good
  split : Reduction (I.copyGraph H.K s.y) H.G (marked H.P)
  placed : H.Placed d s.y
  ready : H.Ready M
  inside : ∀ v, Proper.terminal I.f v = true → H.K v = true → H.P v = true
  source : sub H.P (Proper.terminal I.f)

variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {s : I.Site}
theorem Arena.terminals (h : H.Arena d M s) : I.terminalsIn H.K = H.P := by
  have hh : sub (I.terminalsIn H.K) H.P :=
    fun v hv => h.inside v ((I.trace_in _ _).mp hv).2 ((I.trace_in _ _).mp hv).1
  exact BSet.ext fun v => ⟨hh v,fun hv => (I.trace_in _ _).mpr
    ⟨h.placed.contained v hv,h.source _ hv⟩⟩

end TrailSystem
open TrailSystem
variable {s : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {m : SplitOne}
theorem Site.Focus.arena (h : s.Focus v b) (hm : I.MinPins s.y cut)
    (hs : Mader m) {M : Engine I} (ht : (s.trails v cut m).Ready M) :
    (s.trails v cut m).Arena (s.nowD v) M s := by
  refine ⟨h.toGood,(s.trails_spec v cut hs).2,h.placed hm hs,ht,?_,?_⟩
  · intro x hx hk
    exact (I.trace_in _ _).mpr ⟨(s.core_spec hm v).inside _ hk,hx⟩
  · intro x hx
    exact ((I.trace_in _ _).mp hx).2
end ConstrainedForest.Instance

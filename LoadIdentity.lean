import Weighted
/-! Exact local dual identity. Both active and inactive incidences of the
outer edges are integrated using the same event list. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open BSet
variable {I : Instance} (w : I.Site)

def surplus (B : I.Partition) (v : I.Vertex) :=
  ind (w.G.act B v) * (I.capY w.y (cap w.U (B.fiber v))-2)
def excessAt (B : I.Partition) := rs (List.finRange I.n) (w.surplus B)
def excess := rs w.qs (fun q => q.dt*w.excessAt q.partition)
def idleBill := I.outsideSum w.U w.y (w.G.idle w.qs)
def idleRate (B : I.Partition) :=
  I.outsideSum w.U w.y (fun u => ind (!(w.G.activeAt B u)))
def activeRate (B : I.Partition) :=
  I.outsideSum w.U w.y (fun u => ind (w.G.activeAt B u))

theorem cut_load (B : I.Partition) :
    rs (List.finRange I.n) (fun v => ind (w.G.act B v)*I.capY w.y (cap w.U (B.fiber v))) =
      2*w.G.count B + w.excessAt B := by
  change _ = 2*(rs (List.finRange I.n) (fun v => ind (w.G.act B v))) + rs (List.finRange I.n) (w.surplus B)
  rw [← rs_smul,← rs_add]
  apply rs_congr
  intro v _
  unfold surplus
  grind

theorem step_identity (B : I.Partition) :
    I.insideSum w.U w.y (w.G.rate B) - w.idleRate B =
      2*w.G.count B - w.r + w.excessAt B := by
  have hb : w.activeRate B + w.idleRate B = w.r := I.idle_identity w.U w.zero w.y B
  have hr : I.insideSum w.U w.y (w.G.rate B) + w.activeRate B =
      2*w.G.count B + w.excessAt B :=
    Eq.trans (I.rate_identity w.U w.zero w.y B) (w.cut_load B)
  grind

theorem idle_sum : w.idleBill = rs w.qs (fun q => q.dt*w.idleRate q.partition) := by
  unfold idleBill idleRate outsideSum
  simp only [I.across_eq,← pair_scale]
  rw [← pair_rs]
  rfl

theorem load_sum : I.insideSum w.U w.y (w.G.load w.qs) =
    rs w.qs (fun q => q.dt*I.insideSum w.U w.y (w.G.rate q.partition)) := by
  simp only [I.within_eq]
  exact w.G.load_charge _ _

theorem combined_sum :
    I.insideSum w.U w.y (w.G.load w.qs) - w.idleBill = 2*w.Y - w.r*w.D + w.excess := by
  rw [w.idle_sum,w.load_sum]
  unfold Y growth D time excess
  rw [← rs_sub,← rs_smul,← rs_smul,← rs_sub,← rs_add]
  apply rs_congr
  intro q _
  unfold Event.gainTime
  have hh := w.step_identity q.partition
  have ht := congrArg (fun x => q.dt*x) hh
  dsimp only at ht
  grind

theorem base_bill : I.boundary w.U w.y w.b₀ = w.bill w.ref + w.idleBill := by
  unfold bill idleBill outsideSum b₀
  rw [I.across_eq,I.across_eq,I.across_eq,pair_add]

namespace Good
variable {w : I.Site} (h : w.Good)
include h

theorem surplus_nonneg (B : I.Partition) (v : I.Vertex) : 0 ≤ w.surplus B v := by
  unfold surplus
  cases he : w.G.act B v with
  | false => rw [ind_false,Rat.zero_mul]; exact Rat.le_refl
  | true =>
    have hc := h.covers (cap w.U (B.fiber v)) he
    rw [ind_true,Rat.one_mul]
    grind

theorem excess_nonneg : 0 ≤ w.excess :=
  rs_nonneg (fun q hq => Rat.mul_nonneg (h.growing.event_props hq).1
    (rs_nonneg (fun v _ => h.surplus_nonneg q.partition v)))

theorem price_decomp :
    I.internalCost w.U w.y = w.residual + I.insideSum w.U w.y (w.G.load w.qs) := by
  have he : I.price = fun e => w.finish.d e + w.G.load w.qs e := funext h.growing.residual
  unfold residual
  rw [← I.inside_actual,he,I.within_eq,I.within_eq,I.within_eq]
  exact pair_add (I.within w.U w.y) w.finish.d (w.G.load w.qs)

theorem load_identity :
    I.internalCost w.U w.y - I.boundary w.U w.y w.b₀ =
      2*w.Y - w.r*w.D + w.excess + w.slack := by
  rw [h.price_decomp,w.base_bill]
  have := w.combined_sum
  unfold slack
  grind

theorem full_identity {C p : Rat} (hp : 2*p = w.baseCost-C) :
    2*(I.dropCost w.U w.y (fun e => w.b₀ e+p)-C) =
      2*(2-w.r)*w.D + 2*(w.excess+w.slack) + (2-w.r)*(w.baseCost-C) :=
  I.contract_identity _ _ _ rfl h.load_identity hp
end Good
end ConstrainedForest.Instance.Site
#print axioms ConstrainedForest.Instance.Site.Good.full_identity

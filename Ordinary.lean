import Reverse
/-! Componentwise time savings in the no-request expansion. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def occupied (B : I.Partition) (q : I.Event) := B.onto (I.act q.partition)
def last (B : I.Partition) (qs : I.History) (v : Fin I.n) : Rat :=
  rs qs (fun q => q.dt * ind (I.occupied B q v))
def totalLast (B : I.Partition) (qs : I.History) : Rat :=
  rs (List.finRange I.n) (I.last B qs)

theorem occupied_earlier {q r : I.Event} {B : I.Partition}
    (he : q.partition.refines r.partition) (hb : r.partition.refines B) :
    sub (I.occupied B r) (I.occupied B q) := by
  intro v hv
  obtain ⟨w,hw,hwv⟩ := B.onto_iff.mp hv
  obtain ⟨u,hu,huw⟩ := I.active_predecessor he hw
  refine B.onto_iff.mpr ⟨u,hu,?_⟩
  rw [← r.partition.rep_coarser hb u,huw,hwv]

theorem last_sum (B : I.Partition) (qs : I.History) :
    I.totalLast B qs = rs qs (fun q => q.dt*mass (I.occupied B q)) := by
  unfold totalLast last mass
  rw [rs_swap]
  exact rs_congr (fun q _ => rs_smul _ _ _)

def plainCharge (B : I.Partition) (q : I.Event) : Rat :=
  2*I.count q.partition - 2*mass (I.occupied B q)

theorem plain_sum (B : I.Partition) (qs : I.History) :
    rs qs (fun q => q.dt * I.plainCharge B q) =
      2*I.growth qs - 2*I.totalLast B qs := by
  unfold growth
  rw [I.last_sum,← rs_smul,← rs_smul,← rs_sub]
  apply rs_congr
  intro q _
  unfold plainCharge Event.gainTime
  grind

def ordinary (qs : I.History) : I.Edges :=
  I.rewind I.f I.proper nil qs nil

theorem plain_degree {t : I.EventState} {q : I.Event} {H : I.Edges}
    (href : q.partition.refines t.B) (hs : sub H t.F)
    (hm : (I.backGraph I.f I.proper nil q).minimal H) :
    (I.compressed q.partition).activeDegree H (I.act q.partition) ≤ I.plainCharge t.B q := by
  unfold backGraph at hm
  rw [I.need_components,nil_left] at hm
  apply (I.compressed q.partition).degree_many hm _ (fun _ => Iff.rfl) t.B.rep _
    (I.occupied t.B q) (fun _ hv => t.B.onto_iff.mp hv)
  intro e he
  change t.B.rep (q.partition.rep (I.left e)) = t.B.rep (q.partition.rep (I.right e))
  rw [q.partition.rep_coarser href,q.partition.rep_coarser href]
  exact t.B.rep_eq.mpr (I.edge_connected (hs e he))

theorem zero_price (c : I.Point) : I.priceOf nil c = 0 := by
  unfold priceOf pairCost
  apply rs_eq_zero
  intro e _
  simp [integral,nil]

namespace Grows
variable {I : Instance} {M : I.Edges} {t : I.EventState} {qs : I.History}
  (h : I.Grows M I.initial qs t)
include h

theorem time_last : I.time qs ≤ I.totalLast t.B qs := by
  rw [I.last_sum]
  apply rs_mono
  intro q hq
  obtain ⟨v,hv⟩ := I.act_if_unfinished (h.at_event hq).2.1
  have hp : I.occupied t.B q (t.B.rep v) = true :=
    t.B.onto_iff.mpr ⟨v,hv,rfl⟩
  have hh := Rat.mul_le_mul_of_nonneg_left (mass_positive hp) (h.event_props hq).1
  rwa [Rat.mul_one] at hh

theorem last_nonneg (v : Fin I.n) : 0 ≤ I.last t.B qs v :=
  rs_nonneg (fun _ hq => Rat.mul_nonneg (h.event_props hq).1 (ind_nonneg _))

theorem active_last (u : Fin I.n) : I.time qs - I.idle qs u ≤ I.last t.B qs (t.B.rep u) := by
  unfold time idle last
  rw [← rs_sub]
  apply rs_mono
  intro q hq
  have hd := h.event_props hq
  unfold Event.idle
  cases he : I.activeAt q.partition u with
  | false =>
    simp only [Bool.not_false,ind_true,Rat.mul_one,show q.dt-q.dt = 0 by grind]
    exact Rat.mul_nonneg hd.1 (ind_nonneg _)
  | true =>
    have ho : I.occupied t.B q (t.B.rep u) = true :=
      t.B.onto_iff.mpr ⟨q.partition.rep u,(I.act_rep _ _).trans he,q.partition.rep_coarser hd.2.2.2 u⟩
    simp [ho]
    grind

theorem ordinary_spec :
    I.feasible (I.ordinary qs) ∧ sub (I.ordinary qs) t.F ∧
    I.cost (I.ordinary qs) ≤ 2*I.growth qs - 2*I.totalLast t.B qs := by
  obtain ⟨ok,hf⟩ := h.terminal_ok
  have hx : (I.withNeed I.f I.proper).feasible (cup (cup nil t.F) nil) := by
    rw [nil_left,nil_right]
    exact hf
  have ht := rewind_bound (I:=I) (f:=I.f) (p:=I.proper) (J:=nil) (X:=nil) h
    ok.restricted (sub_refl t.F) hx (nil_sub t.F) (I.plainCharge t.B)
    (fun _ hq _ hs hm => I.plain_degree (h.event_props hq).2.2.2 hs hm)
  dsimp only [initial] at ht
  rw [nil_left,nil_left,I.price_actual,I.zero_price,Rat.zero_add,I.plain_sum] at ht
  exact ht

theorem ordinary_cost : I.cost (I.ordinary qs) ≤ 2*I.growth qs - 2*I.time qs := by
  have := h.ordinary_spec.2.2
  have := h.time_last
  grind

end Grows
end ConstrainedForest.Instance

import Apportion
/-! Charging internal loads only to the active sets of their own strip. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
theorem le_by_eq {x y z : Rat} (e : x=y) (h : y ≤ z) : x ≤ z := e.symm ▸ h
variable (I : Instance)
theorem rate_in (V : I.Cut) (y : I.Point) (B : I.Partition) :
    I.insideSum V y (I.rate B) =
    rs (List.finRange I.n) (fun u => ind (I.act B u)*I.pCut V y (B.fiber u)) := by
  rw [I.within_eq,I.rate_charge]
  simp only [I.p_within]

theorem cut_off {B : I.Partition} {V : I.Cut} (hb : B.stable V) {u : I.Vertex}
    (hu : V u = false) (y : I.Point) : I.pCut V y (B.fiber u) = 0 := by
  have h0 : ∀ v, V v = true → B.fiber u v = false := by
    intro v hv
    apply Bool.eq_false_iff.mpr
    intro he
    have ht := (B.stable_rep V).mp hb v
    rw [B.fiber_mem.mp he,hu,hv] at ht
    contradiction
  apply rs_eq_zero
  intro e _
  split
  next he =>
    obtain ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp he
    simp [cutBit,h0 _ hl,h0 _ hr]
  next => rfl

namespace Site
variable {I : Instance} {w : I.Site}
namespace Good
variable (h : w.Good)
include h
theorem price_interval {q : w.G.Event} (hq : q ∈ w.qs) (v : I.Vertex) :
    I.insideSum (w.strip v) w.y (w.G.rate q.partition) ≤
      2*w.G.localCount (w.strip v) q.partition + portion (w.strip v) (w.surplus q.partition) := by
  have hrate : I.insideSum (w.strip v) w.y (w.G.rate q.partition) =
      rs (List.finRange I.n) (fun u => ind (w.G.act q.partition u)*
        I.pCut (w.strip v) w.y (q.partition.fiber u)) := w.G.rate_in _ _ _
  rw [hrate,w.active_count]
  unfold portion
  rw [← rs_smul,← rs_add]
  apply rs_mono_fin
  intro u
  cases hu : w.strip v u with
  | false =>
    rw [I.cut_off (h.earlier_stable _ hq) hu]
    simp
    exact Rat.le_refl
  | true =>
    have hp := I.p_mono h.nonneg (w.strip_sub v) (q.partition.fiber u)
    have ha := I.a_nonneg h.nonneg w.U (q.partition.fiber u)
    unfold surplus
    rw [I.cut_partition]
    dsimp only
    cases w.G.act q.partition u <;> simp <;> grind

theorem price_load_part (v : I.Vertex) :
    I.insideSum (w.strip v) w.y (w.G.load w.qs) ≤ 2*w.Ypart v+w.Epart v := by
  have hl : I.insideSum (w.strip v) w.y (w.G.load w.qs) =
      rs w.qs (fun q => q.dt * I.insideSum (w.strip v) w.y (w.G.rate q.partition)) := by
    simp only [I.within_eq]
    exact w.G.load_charge _ _
  rw [hl]
  unfold Ypart localGrowth Epart
  rw [← rs_smul,← rs_add]
  apply rs_mono
  intro q hq
  have hp := Rat.mul_le_mul_of_nonneg_left (h.price_interval hq v) (h.growing.event_props hq).1
  grind

theorem price_strip (v : I.Vertex) :
    w.Icost v ≤ 2*w.Ypart v+w.Epart v+w.Rcost v := by
  have he : I.price = fun e => w.finish.d e + w.G.load w.qs e := funext h.growing.residual
  unfold Icost Rcost
  rw [← I.inside_actual,he]
  have he' := I.in_add (w.strip v) w.y w.finish.d (w.G.load w.qs)
  exact le_by_eq he' (by have := h.price_load_part v; grind)
end Good
end Site
end ConstrainedForest.Instance

import Event
import CutOracle
/-! A finite growth history. All time integrals are rational finite sums.
Multiple tight edges can be processed without advancing time. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

structure Event where
  now : I.EventState
  edge : Fin I.m

namespace Event
variable {I : Instance} (q : I.Event)
def dt := q.now.waitFor q.edge
def partition := q.now.B
def next := q.now.after q.edge
def gainTime := q.dt * I.count q.partition
def load (e : Fin I.m) := q.dt * I.rate q.partition e
def idle (u : Fin I.n) := q.dt * ind (!(I.activeAt q.partition u))
end Event

abbrev History := List I.Event
def time (qs : I.History) : Rat := rs qs Event.dt
def growth (qs : I.History) : Rat := rs qs Event.gainTime
def load (qs : I.History) (e : Fin I.m) : Rat := rs qs (fun q => q.load e)
def idle (qs : I.History) (u : Fin I.n) : Rat := rs qs (fun q => q.idle u)

def initial : I.EventState := ⟨nil,I.price⟩

theorem initial_ok (M : I.Edges) : I.initial.Ok M := by
  constructor
  · intro e he; contradiction
  · exact fun e _ => I.nonneg e
  · intro e he; contradiction

inductive Grows (M : I.Edges) : I.EventState → I.History → I.EventState → Prop where
  | stop (s : I.EventState) (ok : s.Ok M) (hf : I.feasible s.F) : Grows M s [] s
  | step (s : I.EventState) (e : Fin I.m) (qs : I.History) (t : I.EventState)
      (ok : s.Ok M) (unfinished : ¬I.feasible s.F) (chosen : s.choose M = some e)
      (tail : Grows M (s.after e) qs t) : Grows M s (⟨s,e⟩::qs) t

def simulate (M : I.Edges) : Nat → I.EventState → I.History × I.EventState
  | 0, s => ([],s)
  | k+1, s =>
    if I.test s.F then ([],s)
    else
      match s.choose M with
      | none => ([],s)
      | some e =>
        let res := simulate M k (s.after e)
        (⟨s,e⟩::res.1,res.2)

theorem simulate_spec {M : I.Edges} (hm : I.feasible M) (k : Nat)
    (s : I.EventState) (ok : s.Ok M) (hk : I.m < card s.F+k) :
    I.Grows M s (I.simulate M k s).1 (I.simulate M k s).2 := by
  induction k generalizing s with
  | zero => have := card_le_n s.F; omega
  | succ k ih =>
    rw [simulate]
    split
    next h => exact .stop s ok ((I.test_spec _).mp h)
    next h =>
      have hu : ¬I.feasible s.F := fun hf => h ((I.test_spec _).mpr hf)
      obtain ⟨e,he⟩ := s.progressing hm hu
      rw [he]
      have hgt := (s.chosen_gt he).2.2
      exact .step s e _ _ ok hu he (ih _ (s.step_ok ok he) (by omega))

def runGrowth (M : I.Edges) := I.simulate M (I.m+1) I.initial

theorem growth_exists {M : I.Edges} (hm : I.feasible M) :
    I.Grows M I.initial (I.runGrowth M).1 (I.runGrowth M).2 :=
  I.simulate_spec hm _ _ (I.initial_ok M) (by omega)

namespace Grows
variable {I : Instance} {M : I.Edges} {s t : I.EventState} {qs : I.History}
variable (h : I.Grows M s qs t)
include h

theorem start_ok : s.Ok M := by cases h <;> assumption
theorem terminal_ok : t.Ok M ∧ I.feasible t.F := by
  induction h with
  | stop _ ok hf => exact ⟨ok,hf⟩
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem subset : sub s.F t.F := by
  induction h with
  | stop => exact sub_refl _
  | step s e _ _ _ _ _ _ ih => exact sub_trans (s.step_old e) ih

theorem refining : s.B.refines t.B := I.components_mono h.subset

theorem length_bound : card s.F+qs.length ≤ card t.F := by
  induction h with
  | stop => simp
  | step s e qs t _ _ hc _ ih =>
    rw [List.length_cons]
    have := (s.chosen_gt hc).2.2
    omega

theorem number : qs.length ≤ I.m := by
  have := h.length_bound
  have := card_le_n t.F
  omega

theorem at_event {q : I.Event} (hq : q ∈ qs) :
    q.now.Ok M ∧ ¬I.feasible q.now.F ∧ q.now.choose M = some q.edge ∧
    sub s.F q.now.F ∧ sub q.next.F t.F := by
  induction h with
  | stop => simp at hq
  | step s e qs t ok hu hc tail ih =>
    rcases List.mem_cons.mp hq with he | he
    · subst q
      exact ⟨ok,hu,hc,sub_refl _,tail.subset⟩
    · obtain ⟨ho,hn,hc',hsub,ht⟩ := ih he
      exact ⟨ho,hn,hc',sub_trans (s.step_old e) hsub,ht⟩

theorem event_props {q : I.Event} (hq : q ∈ qs) :
    0 ≤ q.dt ∧ 2 ≤ I.count q.partition ∧ I.count q.partition ≤ (I.terminals:Rat) ∧
    q.partition.refines t.B := by
  obtain ⟨ho,hn,hc,_,ht⟩ := h.at_event hq
  obtain ⟨a,ha⟩ := I.act_if_unfinished hn
  exact ⟨(q.now.wait_spec ho (argmin_spec hc).1).1,I.two_active ha,
    I.count_le_terminals _,I.components_mono (sub_trans (q.now.step_old q.edge) ht)⟩

theorem time_nonneg : 0 ≤ I.time qs := rs_nonneg (fun _ hq => (h.event_props hq).1)

theorem growth_bounds : 2*I.time qs ≤ I.growth qs ∧ I.growth qs ≤ (I.terminals:Rat)*I.time qs := by
  unfold growth time
  rw [← rs_smul,← rs_smul]
  constructor
  · apply rs_mono
    intro q hq
    have he := h.event_props hq
    rw [Event.gainTime,Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_left he.2.1 he.1
  · apply rs_mono
    intro q hq
    have he := h.event_props hq
    rw [Event.gainTime,Rat.mul_comm (I.terminals:Rat)]
    exact Rat.mul_le_mul_of_nonneg_left he.2.2.1 he.1

theorem idle_bounds (u : Fin I.n) : 0 ≤ I.idle qs u ∧ I.idle qs u ≤ I.time qs := by
  constructor
  · exact rs_nonneg (fun _ hq => Rat.mul_nonneg (h.event_props hq).1 (ind_nonneg _))
  · apply rs_mono
    intro q hq
    have hz := Rat.mul_le_mul_of_nonneg_left
      (ind_le (!(I.activeAt q.partition u))) (h.event_props hq).1
    rwa [Rat.mul_one] at hz

theorem residual (e : Fin I.m) : s.d e = t.d e + I.load qs e := by
  induction h with
  | stop => simp [load]
  | step s d qs t _ _ _ _ ih =>
    change s.d e - s.waitFor d*s.r e = t.d e + I.load qs e at ih
    change s.d e = t.d e + (s.waitFor d*s.r e + I.load qs e)
    grind

theorem load_le (e : Fin I.m) (he : M e = true) : I.load qs e ≤ s.d e := by
  have := h.terminal_ok.1.nonneg e he
  have := h.residual e
  grind

theorem load_nonneg (e : Fin I.m) : 0 ≤ I.load qs e :=
  rs_nonneg (fun _ hq => Rat.mul_nonneg (h.event_props hq).1 (I.rate_nonneg _ e))

theorem residual_le (e : Fin I.m) : t.d e ≤ s.d e := by
  have := h.residual e
  have := h.load_nonneg e
  grind

end Grows
end ConstrainedForest.Instance

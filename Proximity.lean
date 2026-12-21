import Reach
/-! If a vertex ever pays at an active endpoint, a terminal in the
same final component is at distance at most its component budget minus
what the vertex itself paid. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def NearTerminal (M : I.Edges) (P : I.Cut) (p : I.Coord) (T : Rat) (u : I.Vertex) : Prop :=
  ∃ a, P a = true ∧ I.Cheap M a u (T-p u)

theorem propagate_near {M : I.Edges} {P : I.Cut} {p : I.Coord} {T b : Rat}
    {u v : I.Vertex} (hx : I.NearTerminal M P p T u)
    (hc : I.Cheap M u v b) (hp : b + p v ≤ p u) : I.NearTerminal M P p T v := by
  obtain ⟨a,ha,hw⟩ := hx
  exact ⟨a,ha,I.cheap_chain hw hc (by grind)⟩

namespace Site
variable {I : Instance} (w : I.Site)
def available (v : I.Vertex) := I.internalEdges (w.strip v) w.y
def localTerm (v : I.Vertex) := I.terminalsIn (w.strip v)
def credit := w.G.spent w.qs

theorem edge_in {v : I.Vertex} {e : Fin I.m} (he : w.available v e = true) :
    w.strip v (I.left e) = true ∧ w.strip v (I.right e) = true ∧ 0 < w.y e := by
  simp [available,internalEdges,cap,inner,support] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

theorem available_sub (v : I.Vertex) : sub (w.available v) w.M := by
  intro e he
  obtain ⟨hl,hr,hp⟩ := w.edge_in he
  simp [M,internalEdges,cap,inner,support,w.strip_sub v _ hl,w.strip_sub v _ hr,hp]

theorem local_term_mem {u v : I.Vertex} (ht : w.localTerm v u = true) :
    w.strip v u = true := ((I.trace_in _ _).mp ht).1

namespace Good
variable {w : I.Site} (h : w.Good)
include h

theorem credit_bounds {v u : I.Vertex} (hv : w.strip v u = true) :
    0 ≤ w.credit u ∧ w.credit u ≤ w.Tpart v :=
  ⟨h.growing.spent_nonneg u,Rat.le_trans (h.growing.active_last u) (h.time_bound hv)⟩

theorem finish_inside {e : Fin I.m} {v : I.Vertex} (he : w.finish.F e = true)
    (hl : w.strip v (I.left e) = true) : w.available v e = true := by
  have hh : I.misses w.finish.F (w.strip v) :=
    (w.G.components_spec _ _).mp (h.stable_strip v)
  have hr := (hh _ he).symm.trans hl
  have hs : I.support w.y e = true := ((Bool.and_eq_true _ _).mp
    (h.growing.terminal_ok.1.restricted e he)).2
  simp [available,internalEdges,cap,inner,hs,hl,hr]

theorem nearby_cut (v : I.Vertex) :
    ∃ A : I.Cut, w.G.misses w.finish.F A ∧ (∀ u, A u = false → w.credit u = 0) ∧
      ∀ u, A u = true ↔ (w.strip v u = true →
        I.NearTerminal (cap (w.available v) w.finish.F) (w.localTerm v) w.credit (w.Tpart v) u) := by
  classical
  let M := cap (w.available v) w.finish.F
  let N := I.NearTerminal M (w.localTerm v) w.credit (w.Tpart v)
  let A := fun u => decide (w.strip v u = true → N u)
  have ha : ∀ u, A u = true ↔ (w.strip v u = true → N u) := fun _ => decide_eq_true_eq.to_iff
  have ht : sub (Proper.terminal w.G.f) A := by
    rw [w.terminal_restricted]
    intro u hu
    apply (ha _).mpr
    intro hs
    have h0 := (h.credit_bounds hs).2
    exact ⟨u,(I.trace_in _ _).mpr ⟨hs,((I.trace_in _ _).mp hu).2⟩,I.cheap_refl M _ (by grind)⟩
  have hp : w.G.Descends A w.credit w.finish.F := by
    intro e he
    have hh : w.strip v (I.left e) = w.strip v (I.right e) :=
      (w.G.components_spec _ _).mp (h.stable_strip v) e he
    constructor
    · intro hl hpaid
      apply (ha _).mpr
      intro hs
      have ht := hh.trans hs
      have hm : M e = true := (Bool.and_eq_true _ _).mpr ⟨h.finish_inside he ht,he⟩
      exact I.propagate_near ((ha _).mp hl ht) (I.cheap_edge hm) hpaid
    · intro hr hpaid
      apply (ha _).mpr
      intro hs
      have ht := hh.symm.trans hs
      have hm : M e = true := (Bool.and_eq_true _ _).mpr ⟨h.finish_inside he hs,he⟩
      exact I.propagate_near ((ha _).mp hr ht) (I.cheap_sym (I.cheap_edge hm)) hpaid
  obtain ⟨hstable,h0⟩ := h.growing.paid_closure rfl ht hp
  exact ⟨A,hstable,h0,ha⟩

theorem nearby {v u : I.Vertex} (hv : w.strip v u = true) (hp : 0 < w.credit u) :
    I.NearTerminal (w.available v) (w.localTerm v) w.credit (w.Tpart v) u := by
  obtain ⟨A,_,h0,ha⟩ := h.nearby_cut v
  have hu : A u = true := by
    cases he : A u with
    | true => rfl
    | false => have := h0 u he; grind
  obtain ⟨a,ht,F,hs,hl,hc⟩ := (ha u).mp hu hv
  exact ⟨a,ht,F,sub_trans hs (cap_left _ _),hl,hc⟩

end Good
end Site
end ConstrainedForest.Instance

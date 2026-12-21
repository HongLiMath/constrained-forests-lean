import Spent
/-! First contact with a terminal. A potential cut can never separate
the endpoints of the next merge if every unreached vertex is still unpaid. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def Descends (A : I.Cut) (p : I.Coord) (F : I.Edges) :=
  ∀ e, F e = true →
  (A (I.left e) = true → I.price e + p (I.right e) ≤ p (I.left e) → A (I.right e) = true) ∧
  (A (I.right e) = true → I.price e + p (I.left e) ≤ p (I.right e) → A (I.left e) = true)

def GapOK (p : I.Coord) (s : I.EventState) (qs : I.History) :=
  ∀ e, I.price e + I.spent qs (I.left e) + I.spent qs (I.right e) ≤
    s.d e + p (I.left e) + p (I.right e)

theorem gapOK_step {p : I.Coord} {q : I.Event} {qs : I.History} (hd : 0 ≤ q.dt)
    (h : I.GapOK p q.now (q::qs)) : I.GapOK p q.next qs := by
  intro e
  have he := h e
  rw [I.spent_cons,I.spent_cons] at he
  have := I.event_price q hd e
  grind

namespace Grows
variable {I : Instance} {M : I.Edges} {s t : I.EventState} {qs : I.History}
    (g : I.Grows M s qs t)
include g

theorem closure {A : I.Cut} {p : I.Coord} (ht : sub (Proper.terminal I.f) A)
    (hp : I.Descends A p t.F) (hs : I.misses s.F A) (hc : I.GapOK p s qs)
    (h0 : ∀ v, A v = false → p v = I.spent qs v) :
    I.misses t.F A ∧ ∀ v, A v = false → p v = 0 := by
  induction g with
  | stop =>
    exact ⟨hs,fun v hv => (h0 v hv).trans (I.spent_nil v)⟩
  | step s e qs t ho _ he tail ih =>
    let q : I.Event := ⟨s,e⟩
    have hd : 0 ≤ q.dt := (s.wait_spec ho (argmin_spec he).1).1
    have hg : I.GapOK p (s.after e) qs := I.gapOK_step (q:=q) hd hc
    have hz : ∀ v, A v = false → p v = I.spent qs v := by
      intro v hv
      rw [h0 _ hv,I.spent_cons,I.unpaid (q:=q) ((I.components_spec _ _).mpr hs) ht hv,
        Rat.zero_add]
    apply ih hp _ hg hz
    rw [EventState.after,I.miss_union]
    refine ⟨hs,?_⟩
    intro d hde
    simp [Proper.singleton] at hde
    subst d
    have hbound := hg e
    have hzero := tail.start_ok.tight _ (s.step_new e)
    have hm := tail.same_spent (u:=I.left e) (v:=I.right e) (I.edge_connected (s.step_new e))
    obtain ⟨hf,hb⟩ := hp e (tail.subset _ (s.step_new e))
    cases hl : A (I.left e) <;> cases hr : A (I.right e)
    · rfl
    · have := hb hr (by have := hz _ hl; grind)
      exact hl.symm.trans this
    · have := hf hl (by have := hz _ hr; grind)
      exact this.symm.trans hr
    · rfl

theorem paid_closure (hs : s = I.initial) {A : I.Cut}
    (ht : sub (Proper.terminal I.f) A) (hp : I.Descends A (I.spent qs) t.F) :
    I.misses t.F A ∧ ∀ v, A v = false → I.spent qs v = 0 := by
  subst s
  exact g.closure ht hp (fun _ he => by contradiction)
    (fun _ => Rat.le_refl) (fun _ _ => rfl)

end Grows

def Cheap (M : I.Edges) (a b : I.Vertex) (d : Rat) : Prop :=
  ∃ F, sub F M ∧ I.Links F a b ∧ I.cost F ≤ d

theorem cheap_refl (M : I.Edges) (a : I.Vertex) {d : Rat} (hd : 0 ≤ d) : I.Cheap M a a d := by
  refine ⟨nil,nil_sub _,I.links_refl _ _,?_⟩
  rw [← I.price_actual,I.zero_price]
  exact hd

theorem cheap_sym {M : I.Edges} {a b : I.Vertex} {d : Rat} (h : I.Cheap M a b d) :
    I.Cheap M b a d := by
  obtain ⟨F,hf,hl,hc⟩ := h
  exact ⟨F,hf,I.links_symm hl,hc⟩

theorem cheap_chain {M : I.Edges} {a b c : I.Vertex} {x y z : Rat}
    (h : I.Cheap M a b x) (k : I.Cheap M b c y) (he : x+y ≤ z) : I.Cheap M a c z := by
  obtain ⟨F,hf,hl,hc⟩ := h
  obtain ⟨H,hh,hm,hd⟩ := k
  exact ⟨_,sub_cup hf hh,I.links_join hl hm,Rat.le_trans (I.cost_union _ _) (by grind)⟩

theorem cheap_mono {M : I.Edges} {a b : I.Vertex} {x y : Rat} (h : I.Cheap M a b x)
    (he : x ≤ y) : I.Cheap M a b y := by
  obtain ⟨F,hf,hl,hc⟩ := h
  exact ⟨F,hf,hl,Rat.le_trans hc he⟩

theorem cheap_edge {M : I.Edges} {e : Fin I.m} (he : M e = true) :
    I.Cheap M (I.left e) (I.right e) (I.price e) := by
  refine ⟨_,point_sub he,I.edge_connected (e:=e) (by simp [Proper.singleton]),?_⟩
  rw [← I.price_actual,I.point_price]
  exact Rat.le_refl

end ConstrainedForest.Instance

import StripPrice
/-! The active time of a vertex bounds its contribution to every incident
edge. Once two vertices merge, their remaining active times agree. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def spent (qs : I.History) (u : I.Vertex) := I.time qs-I.idle qs u
def pays (q : I.Event) (u : I.Vertex) := q.dt*ind (I.activeAt q.partition u)

theorem spent_cons (q : I.Event) (qs : I.History) (u : I.Vertex) :
    I.spent (q::qs) u = I.pays q u + I.spent qs u := by
  unfold spent time idle pays
  rw [rs_cons,rs_cons,Event.idle]
  cases I.activeAt q.partition u <;> simp <;> grind
theorem spent_nil (u : I.Vertex) : I.spent [] u = 0 := by
  change (0:Rat)-0 = 0
  decide +kernel

theorem event_price (q : I.Event) (hd : 0 ≤ q.dt) (e : Fin I.m) :
    q.now.d e ≤ q.next.d e + I.pays q (I.left e) + I.pays q (I.right e) := by
  have he : q.next.d e = q.now.d e-q.dt*I.rate q.partition e := rfl
  rw [he]
  unfold pays
  cases hc : q.partition.cell (I.left e) (I.right e) with
  | true =>
    rw [I.rate_internal _ hc]
    have := Rat.mul_nonneg hd (ind_nonneg (I.activeAt q.partition (I.left e)))
    have := Rat.mul_nonneg hd (ind_nonneg (I.activeAt q.partition (I.right e)))
    grind
  | false => rw [I.rate_external _ hc]; grind

theorem unpaid {q : I.Event} {A : I.Cut} (hs : q.partition.stable A)
    (ht : sub (Proper.terminal I.f) A) {v : I.Vertex} (hv : A v = false) :
    I.pays q v = 0 := by
  have hn : I.activeAt q.partition v = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨u,hu,hp⟩ := I.proper.has_terminal h
    have := hs v u hu
    rw [hv,ht _ hp] at this
    contradiction
  rw [pays,hn,ind_false,Rat.mul_zero]

namespace Grows
variable {I : Instance} {s t : I.EventState} {qs : I.History} {M : I.Edges}
    (g : I.Grows M s qs t)
include g
theorem spent_nonneg (u : I.Vertex) : 0 ≤ I.spent qs u := by
  have := (g.idle_bounds u).2
  unfold spent
  grind

theorem same_spent {u v : I.Vertex} (h : s.B.cell u v = true) :
    I.spent qs u = I.spent qs v := by
  induction g with
  | stop => rw [I.spent_nil,I.spent_nil]
  | step s e qs t _ _ _ _ ih =>
    rw [I.spent_cons,I.spent_cons,ih (s.step_refines e _ _ h)]
    unfold pays activeAt
    change s.B.cell u v = true at h
    have he : (Event.partition (I:=I) ⟨s,e⟩).cell u = (Event.partition (I:=I) ⟨s,e⟩).cell v :=
      s.B.congr u v h
    rw [he]

theorem spent_bound (e : Fin I.m) : s.d e ≤ t.d e + I.spent qs (I.left e) + I.spent qs (I.right e) := by
  induction g with
  | stop =>
    rw [I.spent_nil,I.spent_nil,Rat.add_zero,Rat.add_zero]
    exact Rat.le_refl
  | step s d qs t ho _ hc _ ih =>
    let q : I.Event := ⟨s,d⟩
    have h0 : 0 ≤ q.dt := (s.wait_spec ho (argmin_spec hc).1).1
    have h1 := I.event_price q h0 e
    change q.next.d e ≤ _ at ih
    change q.now.d e ≤ t.d e + I.spent (q::qs) (I.left e) + I.spent (q::qs) (I.right e)
    rw [I.spent_cons,I.spent_cons]
    grind
end Grows
end ConstrainedForest.Instance

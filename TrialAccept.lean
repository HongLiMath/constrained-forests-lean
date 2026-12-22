import TrialDraw
/-! The physical bill is at most the score actually chosen, and every chosen edge has a realization. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}

theorem from_inventory (ht : H.TrailBound d) (hs : sub q.top H.P) (hl : q.Legal)
    (he : e ∈ H.localList d M q) : H.Actual d M e := by
  obtain ⟨hu,hv,ha,hb,_⟩ := end_info M hl (List.mem_filter.mp he).2
  have h1 := hs _ ha
  have h2 := hs _ hb
  refine ⟨hu,hv,h1,h2,?_⟩
  cases e with
  | access => contradiction
  | table | reserve => exact Rat.le_refl
  | path p =>
    have hp := (List.mem_filter.mp he).1
    exact ht p (by simpa [inventory] using hp) _ _ hu hv h1 h2

theorem accepted_sub (hp : (v q).possible H d M q) :
    InSet (v q).full (H.accepted d L q v) := by
  rw [accepted]
  split
  next he => exact (hp.2.2 ((Bool.and_eq_true _ _).mp he).1).2.2.1
  next => exact fun _ hx => hx

theorem accepted_bill (hp : (v q).possible H d M q) :
    rs (H.accepted d L q v) (Link.length H d) ≤ (H.rewards d).actual L v q := by
  have hx : (H.rewards d).actual L v q =
      rs (v q).full (Link.ticket H d)-q.p*ind (H.succeeds d L q v) := by
    unfold Payoff.actual succeeds
    change _ - (q.p*ind (v q).armed)*ind ((H.rewards d).ok L v q) = _
    cases (v q).armed <;> cases (H.rewards d).ok L v q <;> simp [rewards]
  rw [hx]
  apply Rat.le_trans (rs_mono (g:=Link.ticket H d) (fun i _ => i.length_bound H d))
  rw [accepted]
  cases he : H.succeeds d L q v with
  | false => simp; grind
  | true =>
    have hh := (hp.2.2 ((Bool.and_eq_true _ _).mp he).1).2.2.2.2
    simp only [if_pos,ind_true,Rat.mul_one]
    grind
end ConstrainedForest.Instance.TrailSystem

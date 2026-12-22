import PriceCharge
/-! Each participant is charged against its own refined nodes and these charges are disjoint. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def earnedAt (m : Branch I.n → Law (Draw I)) (r : Branch I.n) :=
  r.p*earnedProb L r m

def activePay (b : I.Cut → Bool) (m : Branch I.n → Law (Draw I)) (r : Branch I.n) :=
  if b r.top then earnedAt L m r else 0

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

variable {p K : Rat}
namespace TrialPlan
variable (t : H.TrialPlan d M L a z D) (o : H.Offers d M (H.trialBook L a D) m)
include t o

theorem paid_nn (hr : q ∈ H.trialBook L a D) :
    0 ≤ earnedAt (H.trialBook L a D) m q :=
  Rat.mul_nonneg (Rat.le_of_lt (t.legal hr).2.2) (o.prob_nn hr)

theorem pay_child (hq : q ∈ L) (hr : r ∈ D q) :
    0 ≤ activePay (H.trialBook L a D) (later L a D) m r := by
  rw [activePay,t.flag hq hr]
  split
  next ha => exact t.paid_nn o (t.keeps_active hq ha hr)
  next => exact Rat.le_refl

theorem pay_one (hp : 0 < p) (hk : 0 ≤ K) (hq : q ∈ L)
    (hb : a q.top = true → q.k ≤ K) :
    p*excluded (H.trialBook L a D) m p a D q ≤
      K*rs (D q) (activePay (H.trialBook L a D) (later L a D) m) := by
  rw [excluded]
  split
  next he =>
    obtain ⟨ha,r,hr,hh⟩ := flag_iff.mp he
    have hv := rs_ge (fun _ hr => t.pay_child o hq hr) hr
    have ht : r.p = q.p := ((t.pass.atNode _ hq).member _ hr).2.2
    rw [activePay,t.flag hq hr,if_pos ha,earnedAt,ht] at hv
    exact ticket_charge (hb ha) hk (t.pass.before.member _ hq).2.2.pos hp hh hv rfl
  next =>
    rw [Rat.mul_zero]
    exact Rat.mul_nonneg hk (rs_nonneg (fun _ hr => t.pay_child o hq hr))

theorem pay_total :
    rs (Strata.splice H.P L D) (activePay (H.trialBook L a D) (later L a D) m) ≤
      earned (H.trialBook L a D) m := by
  have he := coincident_sum (p:=fun r => later L a D r.top)
    t.regional_layout.unique t.pass.after.unique (fun _ hr => t.active_eq hr)
    (earnedAt (H.trialBook L a D) m)
  unfold activePay
  rw [← he]
  apply rs_mono
  intro r hr
  split
  · exact Rat.le_refl
  · exact t.paid_nn o hr
end TrialPlan
end ConstrainedForest.Instance.TrailSystem

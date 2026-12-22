import TicketEnvelope
/-! Charge an entire original participant as soon as any one descendant has the specified deletion probability. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def flagged (R : Book I.n) (m : Branch I.n → Law (Draw I)) (p : Rat)
    (a : I.Cut → Bool) (D : Branch I.n → Book I.n) (q : Branch I.n) :=
  a q.top && (D q).any (fun r => decide (p ≤ earnedProb R r m))

def excluded (R : Book I.n) (m : Branch I.n → Law (Draw I)) (p : Rat)
    (a : I.Cut → Bool) (D : Branch I.n → Book I.n) (q : Branch I.n) :=
  if flagged R m p a D q then q.weight else 0

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

variable {p K : Rat} {R : Book I.n}

theorem flag_iff : flagged R m p a D q = true ↔ a q.top = true ∧ ∃ r ∈ D q, p ≤ earnedProb R r m := by
  simp only [flagged,Bool.and_eq_true,List.any_eq_true,decide_eq_true_iff]

theorem ticket_charge {x f r g k : Rat} (hk : k ≤ K) (hK : 0 ≤ K) (hx : 0 < x)
    (hp : 0 < p) (hr : p ≤ r) (hg : x*r ≤ g) (hf : f=k*x) : p*f ≤ K*g := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt hx)
  have h2 := Rat.mul_le_mul_of_nonneg_right hk (Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hp))
  have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 hg) hK
  rw [hf]
  grind

theorem price_charge {L : Book I.n} (h : H.Offers d M L m)
    (hf : ∀ q ∈ L, 0 < q.p) {g : Branch I.n → Bool}
    (he : ∀ q ∈ L, g q = true → p ≤ earnedProb L q m) :
    p*rs (L.filter g) Branch.p ≤ earned L m := by
  rw [rs_filter,←rs_smul]
  apply rs_mono
  intro q hq
  cases hx : g q with
  | false =>
    rw [ind_false,Rat.zero_mul,Rat.mul_zero]
    exact Rat.mul_nonneg (Rat.le_of_lt (hf _ hq)) (h.prob_nn hq)
  | true =>
    rw [ind_true,Rat.one_mul,Rat.mul_comm p]
    exact Rat.mul_le_mul_of_nonneg_left (he _ hq hx) (Rat.le_of_lt (hf _ hq))
end ConstrainedForest.Instance.TrailSystem

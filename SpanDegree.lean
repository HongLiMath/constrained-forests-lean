import ChainScales
/-! Every gated span of at most 2 l₀ + 10 children has the required
degree bound, including the smaller pieces and intermediate binary nodes. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

variable {i j : Nat}
theorem span_arith {r c l v s k : Rat}
    (hc : c ≤ (1+v)+(1+v)) (hr : r-c ≤ l*v)
    (hv : 0 < v) (hl : l ≤ 2*s+10) (hk : (2*s+12)*v ≤ k) :
    r-2 ≤ k := by
  have := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt hv)
  grind
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem span_length (hj : H.goodGate d M q W j = true) (he : i ≤ j) :
    (H.stretch d M q W i j).length+i=j :=
  w.gate_order.portion_size he (Nat.le_trans (Nat.le_add_right j 2) (good_range hj).2)

theorem span_excess (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hi : H.goodGate d M q W i = true) (hj : H.goodGate d M q W j = true)
    (he : i ≤ j) (hk : j ≤ i+2*chainSize+10) :
    Strata.excess (H.market d M) (unite (H.stretch d M q W i j)) ≤ squareK := by
  have ht := w.span_length hj he
  have hs : (H.stretch d M q W i j).length ≤ 2*chainSize+10 := by omega
  have hr : ((H.stretch d M q W i j).length:Rat) ≤ 2*(chainSize:Rat)+10 := by
    exact_mod_cast hs
  exact span_arith (w.interval_cost h hm hl hi hj he) (w.loss_inside (i:=i) h hm hj)
    nu_pos hr chain_bounds.2.1

theorem span_degree (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hi : H.goodGate d M q W i = true) (hj : H.goodGate d M q W j = true)
    (he : i ≤ j) (hk : j ≤ i+2*chainSize+10) :
    H.bar d M (unite (H.stretch d M q W i j)) ≤ 2+κ^2 := by
  have ht := w.span_excess h hm hl hi hj he hk
  rw [H.market_excess,squareK_eq] at ht
  exact (show ∀ a k : Rat, a-2 ≤ k → a ≤ 2+k by intros; grind) _ _ ht

theorem children_small (ha : A ∈ W.flatten) :
    Strata.excess (H.market d M) A ≤ ν := (eligible_properties (w.unmarked _ ha)).2.2.2.1
end Line
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Line.span_degree

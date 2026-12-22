import GateBracket
/-! Bounded-arity layouts for every long interval at a large merger. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def smallSquare (A : I.Cut) := Strata.excess (H.market d M) A ≤ squareK

def blockEntry (W : Strand I) (a : GatePair) : I.Cut × Book I.n :=
  (unite (H.stretch d M q W a.1 a.2),
    bracket q.p (H.beforeGate d M q W) (H.goodGate d M q W) W.flatten.length a.1 a.2)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

variable {a : GatePair}

namespace Line
variable (w : H.Line d M xs q N W)
include w

variable (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
include h hm hl

theorem bracket_data : BracketData (unite W.flatten) W.flatten
    (H.beforeGate d M q W) (H.goodGate d M q W) (2*chainSize+10)
    (fun A => A ∈ q.kids) (H.smallSquare d M) := by
  refine ⟨w.gate_order,hl.limit w.flat,w.gaps h hm hl,?_,?_⟩
  · intro A ha
    exact ⟨w.flat.incl _ ha,Rat.le_trans (w.children_small ha) nu_square⟩
  · intro i j hi hj he hk
    rw [← Nat.add_assoc] at hk
    exact w.span_excess h hm hl hi hj (Nat.le_of_lt he) hk

theorem entry (ha : a ∈ H.intervals d M q W) :
    Layout (fun A => A ∈ q.kids) (Compact q.p (H.smallSquare d M))
      (H.blockEntry d M q W a).1 (H.blockEntry d M q W a).2 := by
  obtain ⟨hi,hj,hx,_,hk⟩ := (w.tiled h hm hl).spec _ ha
  have ht := (good_range hj).2
  have := chain_long
  exact (w.bracket_data h hm hl).build hi hj (by omega) (by omega) (by omega)

theorem original_free (hp : P ∈ H.pathTiles d M q W) (ha : A ∈ P) :
    A ≠ q.firstKid :=
  (eligible_properties (w.unmarked _ (((w.tile_spec h hm hl).1.within _ hp).incl _ ha))).2.2.1

end Line
end ConstrainedForest.Instance.TrailSystem

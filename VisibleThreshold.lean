import ShortRows
/-! Both kinds of exchanges now use actual comparisons and tested rows. A single threshold retains more than the required price. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

open Trades
structure ExchangeChecks (s : I.Site) (C F : Rat) : Prop where
  rows : ∀ j ∈ levels, I.Tested s.y (H.shortRows d M L a j S)
  near : ∀ j ∈ levels,
    let A := H.rootMoves d M L a j S
    let g := A.fix (frequency j)
    Assessed H d C F (oldPart H d M L a S A g) (A.paid g)
  far : ∀ j ∈ levels,
    let A := H.farMoves d M L a j S
    let g := A.fix (frequency j)
    Assessed H d C F (oldPart H d M L a S A g) (A.paid g)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace FixedTree
variable (t : H.FixedTree d M L a W C F S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N) {E₀ : CircuitFinder}
    (ha : Rect.Asinowski) (he : Hierholzer E₀)
include t h hi ht hn ha he

theorem escape (hw : H.massCost=W) (hb : H.Dstar d ≤ gammaCF^90*H.massCost)
    (hf : H.TrailBound d) (hc : H.BaseComparisons d M L a N S C F E₀)
    (hx : H.ExchangeChecks d M L a S s C F) :
    ∃ j ∈ levels, H.escapeCost d M L a j S < (44/100)*W := by
  apply t.escape_reduction h hi ht hn ha he hw hb hf hc
  · intro j hj
    exact t.sampled.root_estimate hf h hi ht hj t.gap_le (hx.near j hj)
  intro j hj
  exact t.sampled.far_chosen h hi ht hj hf
    (fun _ _ _ hs => t.sampled.short_zero h hi hj (hx.rows j hj) hs)
    t.gap_le (hx.far j hj)
#print axioms escape

end FixedTree
end ConstrainedForest.Instance.TrailSystem

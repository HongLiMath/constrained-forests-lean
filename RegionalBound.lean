import RegionRemainder
/-! Valid regional progress, including all subthreshold records. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
variable (E₀ : CircuitFinder)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

open Rect
variable {E₀} (ha : Asinowski) (he : Hierholzer E₀)
include ha he

include hi
theorem region_bound (ht : I.Tested s.y (H.inkRows d M)) (hf : H.TrailBound d)
    (hy : rs (H.groups d) (H.outCost d) ≤ uPower 90*W) (hj : j ∈ levels)
    (hb : H.baseGap d L a S C F ≤ uPower 35*W)
    (hc : H.Compared d C F (H.regionTrial d M L a j S E₀)) :
    H.regionPrice d M L a j S ≤ (6/10000)*W+(1/128)*H.Wzero L a := by
  have hz := regional_budget (Rat.le_of_lt hi.positive) hb
    (t.region_cost h hi ha he hf hy hj) (t.save_region h hi ha he ht hf hc)
  exact Rat.le_trans (t.region_remainder h j) (price_add hz Rat.le_refl)
#print axioms region_bound

end Sampled
end ConstrainedForest.Instance.TrailSystem

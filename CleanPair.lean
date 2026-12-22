import InnerMiddle
/-! Clean middle differences carry their full-tree prefix colors. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {Q R : Book I.n}

namespace Corridor
variable (w : H.Corridor d M L a S A Q τ) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include w t h hi

theorem clean_pair (hc : H.cleanBlock d M L a S A Q=true) (hq : q ∈ Q) (hr : r ∈ Q)
    (hs : sub (wing A (H.splitLabel d M L a S q) b) (wing A (H.splitLabel d M L a S r) c)) :
    H.need (diff (wing A (H.splitLabel d M L a S r) c) (wing A (H.splitLabel d M L a S q) b)) =
      H.need (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r)) := by
  obtain ⟨hq',hs',_⟩ := w.light _ hq
  obtain ⟨hr',ht',_⟩ := w.light _ hr
  have hu := w.mid_between t h hi (flank_iff.mpr ⟨q,hq,b,rfl⟩)
    (flank_iff.mpr ⟨r,hr,c,rfl⟩) hs
  rw [←Sampled.mix_nested hs]
  exact t.lift_pair hq' hs' hr' ht' (emptyPort_sub hc (by rw [Sampled.mix_nested hs];exact hu))

theorem pair_charge (hn : 0 ≤ τ) (hu : U ∈ H.allWings d M L a S A Q)
    (hv : V ∈ H.allWings d M L a S A Q) (hs : sub U V) :
    H.arrival d M A (diff V U) ≤ 2*τ+3*uPower 90 :=
  Rat.le_trans (h.arrival_mono (w.mid_between t h hi hu hv hs)) (w.mid_charge t h hi hn)

#print axioms clean_pair
#print axioms pair_charge

end Corridor
end ConstrainedForest.Instance.TrailSystem

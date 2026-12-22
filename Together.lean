import RegionMeeting
/-! Structural facts needed for the triple argument follow from a common regional path. -/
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

theorem together (hf : H.TrailBound d) (hn : ∃ q, q ∈ R) (hl : R.length ≤ 16385)
    (hr : InSet (H.regionTargets d M L a j S) R) {label : List Bool}
    (hc : ∀ q ∈ R, H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) q=label) :
    ∃ v x z, H.Gathered d M L a S v x z R := by
  obtain ⟨q,hq,hh⟩ := deepest_exists hn hr
  have ho : InSet (H.ordList L a) R := fun r hu => (regional_iff.mp (hr _ hu)).1
  obtain ⟨v,hv,x,z,hx,hz,hp⟩ := t.common_region h ha he hf (hr q hq) hl
    (fun r hu => ⟨ho r hu,(hc q hq).trans (hc r hu).symm⟩)
  have ht := t.live_subset h hv
  refine ⟨v,x,z,ht,?_,hx,hz,ho,hp,?_,?_⟩
  · obtain ⟨o,hw,rfl⟩ := live_iff.mp hv
    exact (t.region_pos h (step_live.mp hw).1 (step_live.mp hw).2).2.1
  · intro r hu
    obtain ⟨o,hw,hm⟩ := hh v hv r hu
    exact t.meet_low h ht (ho r hu) hx hz (hp r hu) hw hm
  intro u hu r hr
  exact t.full_local_cut h ha he ht (ho u hu) (ho r hr) ((hc u hu).trans (hc r hr).symm)
#print axioms together

end Sampled
end ConstrainedForest.Instance.TrailSystem

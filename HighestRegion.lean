import CommonRegion
/-! Choose an edge whose highest live source is deepest. Every other chosen edge has a live step at least as high. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
variable (E₀ : CircuitFinder)

def Highest (v : Branch I.n) := v ∈ H.liveRegions d M L a j q S ∧
  ∀ u ∈ H.liveRegions d M L a j q S, ConstrainedForest.mass u.top ≤ ConstrainedForest.mass v.top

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

omit t h in
theorem highest_exists (hq : q ∈ H.regionTargets d M L a j S) :
    ∃ v, H.Highest d M L a j q S v := by
  have hp := (show ∀ x : Rat, 1 ≤ 128*x → 0 < x by intros;grind) _ (regional_iff.mp hq).2
  obtain ⟨o,ho,he⟩ := rs_pos hp
  have hv : o.parent ∈ H.liveRegions d M L a j q S := live_iff.mpr ⟨o,step_live.mpr ⟨ho,he⟩,rfl⟩
  obtain ⟨v,hh⟩ := argmin_exists (w:=fun q : Branch I.n => -ConstrainedForest.mass q.top) ⟨_,hv⟩
  obtain ⟨hm,hs⟩ := argmin_spec hh
  exact ⟨_,hm,fun u hu => (show ∀ x y : Rat, -x ≤ -y → y ≤ x by intros;grind) _ _ (hs _ hu)⟩

omit t h in
theorem deepest_exists (hn : ∃ q, q ∈ R) (hr : InSet (H.regionTargets d M L a j S) R) :
    ∃ q ∈ R, ∀ v ∈ H.liveRegions d M L a j q S, ∀ r ∈ R,
      ∃ o ∈ H.liveSteps d M L a j r S, ConstrainedForest.mass v.top ≤
        ConstrainedForest.mass o.parent.top := by
  obtain ⟨q,hq,v,⟨_,hh⟩,ht⟩ := min_witness (E:=fun q => H.Highest d M L a j q S)
    (fun i : Branch I.n => ConstrainedForest.mass i.top) hn (fun q hq => highest_exists (hr _ hq))
  refine ⟨_,hq,?_⟩
  intro u hu r hr
  obtain ⟨w,⟨hw,_⟩,hm⟩ := ht _ hr
  obtain ⟨o,ho,rfl⟩ := live_iff.mp hw
  exact ⟨_,ho,Rat.le_trans (hh _ hu) hm⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem

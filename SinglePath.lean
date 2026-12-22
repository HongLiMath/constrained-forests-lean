import Corridor
/-! The low-trace edges lie on a single path in the induced tree, even for a restricted list of edges. -/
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

omit t h hi in
theorem sublist (hQ : InSet Q R) : H.Corridor d M L a S A R τ :=
  ⟨w.block,w.small,fun q hq => w.light q (hQ _ hq)⟩

theorem exterior (hu : U ∈ H.allWings d M L a S A Q) :
    1-τ-uPower 90 ≤ H.arrival d M A U ∧
    H.arrival d M A U ≤ 1+τ+2*uPower 90 ∧ H.bar d M U ≤ 2+2*τ+3*uPower 90 := by
  obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
  obtain ⟨ho,hs,he⟩ := w.light _ hq
  exact t.wings h hi ho w.block hs b he

theorem path : LineSplits A (H.allWings d M L a S A Q) := by
  constructor
  · intro U hu
    obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
    obtain ⟨ho,hs,_⟩ := w.light _ hq
    exact t.rep_live ho hs b
  · intro U hu
    obtain ⟨_,_,_,rfl⟩ := flank_iff.mp hu
    exact wing_sub _ _ _
  · intro U hu
    obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
    exact flank_iff.mpr ⟨q,hq,!b,wing_flip _ _ _⟩
  · intro U hu V hv
    obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
    obtain ⟨r,hr,c,rfl⟩ := flank_iff.mp hv
    obtain ⟨ho,hs,_⟩ := w.light _ hq
    obtain ⟨hp,ht,_⟩ := w.light _ hr
    exact t.compatible w.block ho hs hp ht b c
  · intro U hu V hv Y hy hd he hf
    have h1 := (w.exterior t h hi hu).1
    have h2 := (w.exterior t h hi hv).1
    have h3 := (w.exterior t h hi hy).1
    obtain ⟨q,hq,_,rfl⟩ := flank_iff.mp hu
    obtain ⟨_,_,_,rfl⟩ := flank_iff.mp hv
    obtain ⟨_,_,_,rfl⟩ := flank_iff.mp hy
    obtain ⟨ho,hs,_⟩ := w.light _ hq
    exact t.no_three h hi w.block ho hs (wing_sub _ _ _) (wing_sub _ _ _) (wing_sub _ _ _)
      hd he hf h1 h2 h3 w.small
#print axioms path

end Corridor
end ConstrainedForest.Instance.TrailSystem

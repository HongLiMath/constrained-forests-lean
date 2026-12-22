import RegionalCount
/-! The prefix palette bound for the combined purchases and its simultaneous deletion certificate. -/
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
theorem regional_palette (ht : I.Tested s.y (H.inkRows d M)) (hf : H.TrailBound d) (j : Nat) :
    AtMost (verts H.P) (H.sampleTree d M L a S) (H.regionGraph d M L a j S E₀)
      ((H.regionTargets d M L a j S).map (repEdge M S)) H.need 16384 := by
  apply palette_of_classes
  intro label R _ hr hp
  apply Nat.le_of_not_lt
  intro hn
  let Q := R.take 16385
  have hx : Q.length=16385 := by rw [show Q=R.take 16385 from rfl,List.length_take];omega
  have hu : ∃ q, q ∈ Q := List.exists_mem_of_ne_nil Q (by intro h;rw [h] at hx;contradiction)
  obtain ⟨v,x,z,hg⟩ := t.together h ha he hf hu (Nat.le_of_eq hx)
    (fun _ hm => (hr _ (List.mem_of_mem_take hm)).1)
    (label:=label) (fun _ hm => (hr _ (List.mem_of_mem_take hm)).2)
  have hh := hg.region_count t h hi ht hp.take
  omega

theorem save_region (ht : I.Tested s.y (H.inkRows d M)) (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.regionTrial d M L a j S E₀)) :
    rs (H.regionTargets d M L a j S) Branch.p ≤
      49152*(H.baseGap d L a S C F+rs (H.regionGraph d M L a j S E₀) (H.roadFee d)) := by
  have hs : Subfamily (H.ordList L a) (H.regionTargets d M L a j S) :=
    ⟨t.ord_distinct.filter _,fun _ hx => (regional_iff.mp hx).1⟩
  have hh := t.save_color h.placed.nonneg hf hc hs (t.region_supported h ha he j)
    (fun _ hq => t.region_hit h ha he hf hq) (t.regional_palette h hi ha he ht hf j)
  rw [show (3:Rat)*(↑(16384:Nat):Rat)=49152 by decide +kernel] at hh
  exact hh
#print axioms save_region

end Sampled
end ConstrainedForest.Instance.TrailSystem

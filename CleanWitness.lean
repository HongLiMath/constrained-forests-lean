import InnerWitness
/-! The deepest clean witness gives two colors even when the credited edges belong to different ancestors. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def CleanWitness (G : Graph I.Vertex) (r : Branch I.n) (A : I.Cut) :=
  IsBlock H.P (H.sourceBook L a) A ∧ H.cleanAt d M L a S A=true ∧
  r ∈ H.lowEdges d M L a S A ∧ H.WitnessAt d M L a S G r A

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

variable {G : Graph I.Vertex} {label : List Bool} {k₀ : Nat}

theorem low_down (ha : IsBlock H.P (H.sourceBook L a) A)
    (hb : IsBlock H.P (H.sourceBook L a) B) (hl : q ∈ H.lowEdges d M L a S B)
    (hs : sub q.top A) (hm : ConstrainedForest.mass A ≤ ConstrainedForest.mass B) :
    q ∈ H.lowEdges d M L a S A := by
  obtain ⟨hq,ht,he⟩ := low_iff.mp hl
  exact low_iff.mpr ⟨hq,hs,Rat.le_trans (t.aug_mono h (t.ancestors hq ha hb hs ht hm)) he⟩

include hi
theorem clean_classes (ht : I.Tested s.y (H.inkRows d M))
    (hw : ∀ q ∈ Q, ∃ B, H.CleanWitness d M L a S G q B) :
    AtMost (verts H.P) (H.sampleTree d M L a S) G (Q.map (repEdge M S)) H.need 2 := by
  apply palette_of_classes
  intro u R hn hr hp
  obtain ⟨r,hr',A,⟨ha,hc,_,he⟩,hm⟩ := min_witness ConstrainedForest.mass hn
    (fun q hq => hw q (hr _ hq).1)
  refine low_clean t h hi ht ha hc ?_ hp
  intro q hq
  obtain ⟨B,⟨hb,_,hl,_⟩,hm⟩ := hm q hq
  have hs := t.forced_inside (low_iff.mp hl).1 ha he ((hr q hq).2.trans (hr r hr').2.symm)
  exact t.low_down h ha hb hl hs hm
#print axioms clean_classes

end Sampled
end ConstrainedForest.Instance.TrailSystem

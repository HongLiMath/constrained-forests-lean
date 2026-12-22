import LowChildren
/-! The five-color lemma for a joint purchase with clean children, with no bound on the parent trace. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h hi

variable {G : Graph I.Vertex} {label : List Bool} {k₀ : Nat}

theorem five_colors (ht : I.Tested s.y (H.inkRows d M))
    (hw : ∀ q ∈ Q, ∃ o, H.PairWitness d M L a S G q o) :
    AtMost (verts H.P) (H.sampleTree d M L a S) G (Q.map (repEdge M S)) H.need 5 := by
  apply palette_of_classes
  intro u R hn hr hp
  obtain ⟨v,hv,o,⟨_,_,hb,hc,_,he⟩,hm⟩ := min_witness
    (fun i : Rise I.n => ConstrainedForest.mass i.parent.top) hn
    (fun q hq => hw q (hr _ hq).1)
  refine t.five_below h hi ht hb hc ?_ ?_ hp
  · intro q hq
    obtain ⟨_,⟨ho,_⟩,_⟩ := hm _ hq
    exact ⟨ho,t.forced_inside ho (t.ord_block hb) he ((hr _ hq).2.trans (hr _ hv).2.symm)⟩
  intro q hq
  obtain ⟨i,⟨_,ho,_,_,hl,_⟩,hm⟩ := hm _ hq
  exact ⟨i,ho,hm,hl⟩

theorem save_five (ht : I.Tested s.y (H.inkRows d M)) (hd : Nonneg H.P d)
    (hf : H.TrailBound d) (hc : H.Compared d C F (H.colorGraph d M L a S G Q))
    (hg : Supported (verts H.P) G) (hu : Q.Nodup)
    (hw : ∀ q ∈ Q, ∃ o, H.PairWitness d M L a S G q o) :
    rs Q Branch.p ≤ 15*(H.baseGap d L a S C F + rs G (H.roadFee d)) := by
  have hs : Subfamily (H.ordList L a) Q := by
    refine ⟨hu,?_⟩
    intro q hq
    obtain ⟨_,he,_⟩ := hw _ hq
    exact he
  have hh : ∀ q ∈ Q, ∃ i ∈ G, straddles (H.splitLabel d M L a S q) i=true := by
    intro q hq
    obtain ⟨_,_,_,_,_,_,i,hi,_,_,he⟩ := hw _ hq
    exact ⟨i,hi,he⟩
  have ha := t.save_color hd hf hc hs hg hh (t.five_colors h hi ht hw)
  rw [show (3:Rat)*(↑(5:Nat):Rat)=15 by decide +kernel] at ha
  exact ha
#print axioms save_five

end Sampled
end ConstrainedForest.Instance.TrailSystem

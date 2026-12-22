import IntactBlocks
import SweepBound
/-! Inside a fixed block the local tree and the two shores of any descendant edge have already been determined. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def SameBelow (A : I.Cut) (S S' : Choice I) :=
  ∀ r ∈ H.sourceBook L a, sub r.top A → S r=S' r
variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

variable {S' : Choice I}
namespace SameBelow
variable (t : H.Sampled d M L a W S) (t' : H.Sampled d M L a W S')
    (w : H.SameBelow L a A S S') (h : H.Arena d M s)
include t t' w

omit t t' in
theorem subset (hs : sub B A) : H.SameBelow L a B S S' :=
  fun r hr hu => w r hr (sub_trans hu hs)

omit t' in
theorem within (ha : IsBlock H.P (H.sourceBook L a) A) :
    withinTree (H.coarseBott d) (H.sourceBook L a) (localEdges M S) A =
    withinTree (H.coarseBott d) (H.sourceBook L a) (localEdges M S') A := by
  obtain ⟨hp,hr,_⟩ := t.joined.part ha
  unfold withinTree frame
  congr 1
  apply flat_congr
  intro q hq
  rw [strand,strand,localEdges,localEdges,w q (hr q hq) (hp.member _ hq).1]

theorem label (ha : IsBlock H.P (H.sourceBook L a) A)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A) (hx : A x=true) :
    H.splitLabel d M L a S q x = H.splitLabel d M L a S' q x := by
  have hu := (ordinary_iff.mp hq).1
  have he : repEdge M S q = repEdge M S' q := by
    rw [repEdge,repEdge,localEdges,localEdges,w _ hu hs]
  have hm := t.joined.has ha hu hs (i:=repEdge M S q) (by rw [t.sole hq];simp)
  have hm' := t'.joined.has ha hu hs (i:=repEdge M S' q) (by rw [t'.sole hq];simp)
  exact (t.joined.restrict ha hm hx).symm.trans (Eq.trans
    (by rw [withinLabel,he,w.within t ha];rfl) (t'.joined.restrict ha hm' hx))

theorem side (ha : IsBlock H.P (H.sourceBook L a) A)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A) (b : Bool) :
    wing A (H.splitLabel d M L a S q) b = wing A (H.splitLabel d M L a S' q) b := by
  funext x
  by_cases hx : A x=true
  · rw [wing,wing,w.label t t' ha hq hs hx]
  simp [wing,hx]

end SameBelow
end ConstrainedForest.Instance.TrailSystem

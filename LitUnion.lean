import DrawnPieces
/-! Reusable three-part test for pieces bounded by at most three light edges. -/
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

open Sampled
namespace Lit
variable (w : H.Lit d M L a S A Q) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) (ht : I.Tested s.y (H.inkRows d M))
include w t h hi ht

omit t h hi ht in
theorem subset (hr : InSet Q R) : H.Lit d M L a S A R :=
  ⟨w.block,fun _ hq => w.valid _ (hr _ hq)⟩

omit hi ht in
theorem line : H.Corridor d M L a S A Q traceLimit := by
  refine ⟨w.block,trace_quarter,?_⟩
  intro q hq
  obtain ⟨ho,hs,he⟩ := w.valid _ hq
  exact ⟨ho,hs,Rat.le_trans (t.trace_le h A q) he⟩

theorem union_zero (hn : Q.length ≤ 3) (hd : disj U V)
    (hu : H.Encoded d M L a S A Q U) (hv : H.Encoded d M L a S A Q V)
    (h0 : I.f U=true) (h1 : I.f V=true)
    (hU : H.bar d M U ≤ 2+4*traceLimit+5*uPower 90)
    (hV : H.bar d M V ≤ 2+4*traceLimit+5*uPower 90)
    (hW : H.bar d M (cup U V) ≤ 2+4*traceLimit+5*uPower 90) :
    I.f (cup U V)=false := by
  apply Bool.eq_false_iff.mpr
  intro h2
  exact t.prohibit h hi ht w.block (hu.duo_support hv) (duo_apart hd)
    (hu.both hv (fun _ hq => ⟨(w.valid _ hq).1,(w.valid _ hq).2.1⟩))
    hn (fun _ hq => (w.valid _ hq).2.2) h0 h1 h2 (twin_bound hU hV) hW

end Lit
end ConstrainedForest.Instance.TrailSystem

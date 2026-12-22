import ShortMarks
/-! Orient each private side away from a common terminal and restrict it to the specified child. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def oriented (A : I.Cut) (x : I.Vertex) (v : Branch I.n) :=
  wing A (H.splitLabel d M L a S v) (!(H.splitLabel d M L a S v x))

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

omit t h in
theorem oriented_sub : sub (H.oriented d M L a S A x q) A := wing_sub _ _ _

omit t h in
theorem oriented_eq (hs : sub A H.P) (x : I.Vertex) (q : Branch I.n) :
    H.oriented d M L a S A x q =
      cap A (side (verts H.P) (H.sampleTree d M L a S) x (repEdge M S q)) := by
  funext v
  cases hv : A v with
  | false => simp [oriented,cap,wing,hv]
  | true =>
    rw [oriented,cap,FG.side,rooted_on (mem_verts.mpr (hs _ hv)),wing,hv]
    unfold splitLabel
    exact (show ∀ u v : Bool, (true && (u == !v))=(true && (u != v)) by decide) _ _

omit t h in
theorem oriented_pair (x : I.Vertex) (q : Branch I.n) (u v : I.Vertex)
    (hu : A u=true) (hv : A v=true) :
    H.splitLabel d M L a S q u=H.splitLabel d M L a S q v ↔
    H.oriented d M L a S A x q u=H.oriented d M L a S A x q v := by
  rw [oriented,wing,wing,hu,hv]
  exact (show ∀ a b c : Bool, a=b ↔ (true && (a == !c))=(true && (b == !c)) by decide) _ _ _

omit h in
theorem oriented_laminar (hs : sub A H.P) (hx : H.P x=true)
    (hq : q ∈ H.shortMarks d M L a S D A) (hr : r ∈ H.shortMarks d M L a S D A) :
    let X := H.oriented d M L a S A x
    sub (X q) (X r) ∨ sub (X r) (X q) ∨ disj (X q) (X r) := by
  dsimp only
  rw [oriented_eq hs,oriented_eq hs]
  rcases t.tree.laminar (t.rep_mem (mark_iff.mp hq).1) (t.rep_mem (mark_iff.mp hr).1)
      (mem_verts.mpr hx) with he|he|he
  · left;intro i hi;simp [cap] at hi ⊢;exact ⟨hi.1,he i hi.2⟩
  · right;left;intro i hi;simp [cap] at hi ⊢;exact ⟨hi.1,he i hi.2⟩
  right;right;intro i hi
  simp [cap] at hi
  simp [cap,he _ hi.2]

theorem oriented_mass (hs : sub A H.P) (x : I.Vertex) (hq : q ∈ H.shortMarks d M L a S D A) :
    1 ≤ 2*H.arrival d M A (H.oriented d M L a S A x q) := by
  obtain ⟨ho,hu,ht,_⟩ := mark_iff.mp hq
  exact (show ∀ t d u r : Rat, t ≤ d → 10000*d ≤ 1 → 1000000000*u ≤ 1 →
    1-t-u ≤ r → 1 ≤ 2*r by intros;grind) _ _ _ _ ht trace_tiny
    (up_tiny (by decide : 0 < 90)) (t.outside_lower h ho hs hu (!(H.splitLabel d M L a S q x)))

end Sampled
end ConstrainedForest.Instance.TrailSystem

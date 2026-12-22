import InsideDifference
/-! The part between any two nested light shores has near-minimum degree. -/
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

omit hi in
theorem terminal_cost (hq : q ∈ Q) :
    H.internalCut d M A (H.splitLabel d M L a S q) ≤ 1+τ+uPower 90 := by
  obtain ⟨ho,_,he⟩ := w.light _ hq
  exact (show ∀ x m b u : Rat, x-m ≤ b → m ≤ 1+u → x ≤ 1+b+u by
    intros;grind) _ _ _ _ he (t.rep_mass h ho).2

theorem pair_degree (hn : 0 ≤ τ) (hu : U ∈ H.allWings d M L a S A Q)
    (hv : V ∈ H.allWings d M L a S A Q) (hs : sub U V) :
    H.bar d M (diff V U) ≤ 2+4*τ+5*uPower 90 := by
  have he := w.pair_charge t h hi hn hu hv hs
  have hz : sub (diff V U) A := fun i hh =>
    (w.path t h hi).below _ hv _ ((Bool.and_eq_true _ _).mp hh).1
  rw [Arena.degree_sub hz]
  obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
  obtain ⟨r,hr,c,rfl⟩ := flank_iff.mp hv
  exact (show ∀ x y z k b u : Rat,
    k ≤ x+y → x ≤ 1+b+u → y ≤ 1+b+u → z ≤ 2*b+3*u → k+z ≤ 2+4*b+5*u by
      intros;grind) _ _ _ _ _ _ (h.internal_diff _ _ _ b c) (w.terminal_cost t h hq)
        (w.terminal_cost t h hr) he

theorem end_degree (hn : 0 ≤ τ) (hu : U ∈ H.allWings d M L a S A Q) :
    H.bar d M U ≤ 2+4*τ+5*uPower 90 :=
  (show ∀ x b u : Rat, x ≤ 2+2*b+3*u → 0 ≤ b → 0 ≤ u → x ≤ 2+4*b+5*u by
    intros;grind) _ _ _ (w.exterior t h hi hu).2.2 hn (up_nn _)

end Corridor
end ConstrainedForest.Instance.TrailSystem

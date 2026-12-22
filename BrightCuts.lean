import RegionalBound
/-! A common corridor for two-sided reattachments and two-sided cuts reaching the root. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
def twin (A : I.Cut) (q : Branch I.n) := I.f (wing A (H.splitLabel d M L a S q) true) &&
  I.f (wing A (H.splitLabel d M L a S q) false)

structure Bright (A : I.Cut) (Q : Book I.n) : Prop where
  block : IsBlock H.P (H.sourceBook L a) A
  valid : ∀ q ∈ Q, q ∈ H.ordList L a ∧ sub q.top A ∧ H.augTrace d M L a S q A < betaAt j ∧
    H.twin d M L a S A q=true

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

theorem twin_iff : H.twin d M L a S A q=true ↔
    ∀ b, I.f (wing A (H.splitLabel d M L a S q) b)=true := by
  rw [twin,Bool.and_eq_true]
  exact ⟨fun hh b => by cases b;exact hh.2;exact hh.1,fun hh => ⟨hh true,hh false⟩⟩

theorem beta_trace (j : Nat) : betaAt j ≤ traceLimit :=
  (show ∀ x y : Rat, 0 < x → 16384*x ≤ y → x ≤ y by intros;grind)
    _ _ (beta_pos j) (target_tiny j)

theorem beta_small (j : Nat) : 4*betaAt j ≤ 1 :=
  (show ∀ x y : Rat, 16384*x ≤ y → 10000*y ≤ 1 → 4*x ≤ 1 by intros;grind)
    _ _ (target_tiny j) trace_tiny

namespace Bright
variable (w : H.Bright d M L a j S A Q) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M))
include w

theorem lower : InSet (H.lowEdges d M L a S A) Q := by
  intro q hq
  obtain ⟨hu,hs,he,_⟩ := w.valid _ hq
  exact low_iff.mpr ⟨hu,hs,Rat.le_trans (Rat.le_of_lt he) (beta_trace j)⟩

theorem lit : H.Lit d M L a S A Q :=
  ⟨w.block,fun _ hq => low_iff.mp (w.lower _ hq)⟩

theorem lit_side (hu : U ∈ H.allWings d M L a S A Q) : I.f U=true := by
  obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
  exact twin_iff.mp (w.valid _ hq).2.2.2 b

include t h
theorem line : H.Corridor d M L a S A Q (betaAt j) := by
  refine ⟨w.block,beta_small j,?_⟩
  intro q hq
  obtain ⟨hu,hs,he,_⟩ := w.valid _ hq
  exact ⟨hu,hs,Rat.le_trans (t.trace_le h _ _) (Rat.le_of_lt he)⟩

include hi ht
theorem inactive (hm : ∃ q, q ∈ Q) : I.f A=false := by
  obtain ⟨q,hq⟩ := hm
  have hu := twin_iff.mp (w.valid _ hq).2.2.2
  exact w.lit.one_cut t h hi ht hq true (hu true) (hu false)

theorem between (hu : U ∈ H.allWings d M L a S A Q)
    (hv : V ∈ H.allWings d M L a S A Q) (hs : sub U V) : I.f (diff V U)=false :=
  w.lit.two_cut t h hi ht hu hv hs (w.lit_side hu) (w.lit_side hv)
end Bright
end ConstrainedForest.Instance.TrailSystem

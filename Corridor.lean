import EndPieces
/-! Wings of an arbitrary list of light ordinary edges and the middle piece used by the cleanliness test. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def allWings (A : I.Cut) (Q : Book I.n) := Q.flatMap fun r =>
  [wing A (H.splitLabel d M L a S r) true,wing A (H.splitLabel d M L a S r) false]
def pole (A : I.Cut) (Q : Book I.n) (b : Bool) :=
  if b then firstEnd (H.allWings d M L a S A Q) else lastEnd (H.allWings d M L a S A Q)
def midLane (A : I.Cut) (Q : Book I.n) :=
  if Q.isEmpty then nil else diff A (cup (H.pole d M L a S A Q true) (H.pole d M L a S A Q false))
structure Corridor (A : I.Cut) (Q : Book I.n) (τ : Rat) : Prop where
  block : IsBlock H.P (H.sourceBook L a) A
  small : 4*τ ≤ 1
  light : ∀ q ∈ Q, q ∈ H.ordList L a ∧ sub q.top A ∧ H.plainTrace d M L a S q A ≤ τ

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {Q R : Book I.n}

theorem flank_iff : U ∈ H.allWings d M L a S A Q ↔
    ∃ q ∈ Q, ∃ b, U=wing A (H.splitLabel d M L a S q) b := by
  rw [allWings,List.mem_flatMap]
  constructor
  · rintro ⟨q,hq,hu⟩
    refine ⟨q,hq,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  · rintro ⟨q,hq,b,rfl⟩
    exact ⟨q,hq,by cases b <;> simp⟩
theorem wing_flip (A X : I.Cut) (b : Bool) : diff A (wing A X b)=wing A X (!b) := by
  funext i
  unfold diff wing
  cases A i <;> cases X i <;> cases b <;> rfl

theorem corridor_live (hm : ∃ q, q ∈ Q) :
    ∃ U, U ∈ H.allWings d M L a S A Q := by
  obtain ⟨q,hq⟩ := hm
  exact ⟨_,flank_iff.mpr ⟨q,hq,true,rfl⟩⟩

theorem lane_empty (he : Q=[]) : H.midLane d M L a S A Q=nil := by
  subst Q;rfl
end ConstrainedForest.Instance.TrailSystem

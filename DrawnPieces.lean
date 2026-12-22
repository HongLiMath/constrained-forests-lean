import PairDegree
/-! Sets determined by a list of edge labels are closed under differences in the block. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def Encoded (A : I.Cut) (Q : Book I.n) (U : I.Cut) := sub U A ∧
  ∀ x z, A x=true → A z=true → U x≠U z →
    ∃ q ∈ Q, H.splitLabel d M L a S q x≠H.splitLabel d M L a S q z

structure Lit (A : I.Cut) (Q : Book I.n) : Prop where
  block : IsBlock H.P (H.sourceBook L a) A
  valid : ∀ q ∈ Q, q ∈ H.ordList L a ∧ sub q.top A ∧ H.augTrace d M L a S q A ≤ traceLimit

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {Q R : Book I.n}

theorem Encoded.differs (hu : H.Encoded d M L a S A Q U)
    (hv : H.Encoded d M L a S A Q V) :
    H.Encoded d M L a S A Q (diff U V) := by
  refine ⟨fun _ hh => hu.1 _ ((Bool.and_eq_true _ _).mp hh).1,?_⟩
  intro x z hx hz he
  by_cases h1 : U x=U z
  · apply hv.2 _ _ hx hz
    intro h2
    exact he (by rw [diff,diff,h1,h2])
  · exact hu.2 _ _ hx hz h1

theorem flank_code (hu : U ∈ H.allWings d M L a S A Q) :
    H.Encoded d M L a S A Q U := by
  obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
  refine ⟨wing_sub _ _ _,?_⟩
  intro x z hx hz he
  exact ⟨q,hq,fun hh => he (by simp [wing,hx,hz,hh])⟩

theorem Encoded.duo_support (hu : H.Encoded d M L a S A Q U)
    (hv : H.Encoded d M L a S A Q V) (i : Fin 2) : sub (duo U V i) A := by
  unfold duo
  split
  · exact hu.1
  · exact hv.1

theorem Encoded.both (hu : H.Encoded d M L a S A Q U)
    (hv : H.Encoded d M L a S A Q V)
    (hs : ∀ q ∈ Q, q ∈ H.ordList L a ∧ sub q.top A) :
    H.Drawn d M L a S (duo U V) A Q := by
  refine ⟨hs,?_⟩
  intro i
  unfold duo
  split
  · exact hu.2
  · exact hv.2

theorem twin_bound (hu : H.bar d M U ≤ τ) (hv : H.bar d M V ≤ τ)
    (i : Fin 2) : H.bar d M (duo U V i) ≤ τ := by
  unfold duo
  split <;> assumption
end ConstrainedForest.Instance.TrailSystem

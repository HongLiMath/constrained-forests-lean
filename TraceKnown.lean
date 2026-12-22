import LocalChoices
/-! Anchor tables and the internal cut function only read the local restriction of a shore. -/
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

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

variable {S' : Choice I}
namespace SameBelow
variable (t : H.Sampled d M L a W S) (t' : H.Sampled d M L a W S')
    (w : H.SameBelow L a A S S') (h : H.Arena d M s)
include t t' w

theorem middle (ha : IsBlock H.P (H.sourceBook L a) A)
    (hu : ∀ q ∈ Q, q ∈ H.ordList L a ∧ sub q.top A) :
    H.midLane d M L a S A Q=H.midLane d M L a S' A Q := by
  have he : H.allWings d M L a S A Q=H.allWings d M L a S' A Q := by
    apply flat_congr
    intro q hq
    obtain ⟨hr,hs⟩ := hu _ hq
    rw [w.side t t' ha hr hs true,w.side t t' ha hr hs false]
  simp only [midLane,pole,he]

include h in
theorem trace (ha : IsBlock H.P (H.sourceBook L a) A)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A) :
    H.augTrace d M L a S q A = H.augTrace d M L a S' q A := by
  unfold augTrace plainTrace
  rw [internal_wing _ _ _ _ _ true,internal_wing _ _ _ _ (H.splitLabel d M L a S' q) true,
    w.side t t' ha hq hs true,w.side t t' ha hq hs (!true)]
  congr 1
  apply rs_congr
  intro r _
  by_cases hc : coveredBy r.top A=true
  · simp only [hc,if_true,regCharge]
    split
    · rfl
    exact rs_congr fun _ hk => (t.prepared.table_legal h hk).agree
      (fun _ hx => w.label t t' ha hq hs (covered_iff.mp hc _ hx))
  simp [hc]

include h in
theorem low (ha : IsBlock H.P (H.sourceBook L a) A) :
    H.lowEdges d M L a S A=H.lowEdges d M L a S' A := by
  apply List.filter_congr
  intro q hq
  by_cases hc : coveredBy q.top A=true
  · rw [w.trace t t' h ha hq (covered_iff.mp hc)]
  simp [hc]

include h in
theorem lowLane (ha : IsBlock H.P (H.sourceBook L a) A) :
    H.midLane d M L a S A (H.lowEdges d M L a S A)=
    H.midLane d M L a S' A (H.lowEdges d M L a S' A) := by
  rw [← w.low t t' h ha]
  exact w.middle t t' ha (fun _ hq => ⟨(low_iff.mp hq).1,(low_iff.mp hq).2.1⟩)

end SameBelow
end ConstrainedForest.Instance.TrailSystem

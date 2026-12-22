import LargeEvents
/-! The complete set of low-trace edges in a block, and the two tests for increment records. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def lowEdges (A : I.Cut) := (H.ordList L a).filter fun q =>
  coveredBy q.top A && decide (H.augTrace d M L a S q A ≤ traceLimit)
def cleanAt (A : I.Cut) := H.cleanBlock d M L a S A (H.lowEdges d M L a S A)
def openEdges (G : Graph I.Vertex) (A : I.Cut) := G.filter (straddles A)
def sparseAt (A : I.Cut) := decide ((openEdges (H.sampleTree d M L a S) A).length ≤ 4096)
def recordOK := if sourceFlag L a o.parent.top then H.cleanAt d M L a S o.parent.top
  else H.sparseAt d M L a S o.parent.top

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

theorem low_iff : q ∈ H.lowEdges d M L a S A ↔
    q ∈ H.ordList L a ∧ sub q.top A ∧ H.augTrace d M L a S q A ≤ traceLimit := by
  simp [lowEdges,covered_iff]

theorem low_lit (ha : IsBlock H.P (H.sourceBook L a) A) :
    H.Lit d M L a S A (H.lowEdges d M L a S A) :=
  ⟨ha,fun _ hq => low_iff.mp hq⟩

theorem low_clean (t : H.Sampled d M L a W S) (h : H.Arena d M s)
    (hi : H.InitialBounds d M s W C F T) (ht : I.Tested s.y (H.inkRows d M))
    (ha : IsBlock H.P (H.sourceBook L a) A) (hc : H.cleanAt d M L a S A=true)
    (hr : InSet (H.lowEdges d M L a S A) R)
    (hp : R.Pairwise (fun q r => ¬H.SamePrefix d M L a S q r)) : R.length ≤ 2 :=
  (low_lit ha).two_colors t h hi ht hc hr hp

theorem jump_partition (hl : H.largeAt d M L a j q S o=true) :
    H.redirect d M L a j q S o=true ∨ H.veer d M L a j q S o=true := by
  by_cases hv : H.minPort d M o (H.splitLabel d M L a S q) < etaAt j
  · exact .inr (veer_iff.mpr ⟨hl,hv⟩)
  exact .inl (redirect_iff.mpr ⟨(largeAt_iff.mp hl).1,
    (largeAt_iff.mp hl).2.1,Rat.not_lt.mp hv⟩)

theorem Sampled.redirect_once (t : H.Sampled d M L a W S) (h : H.Arena d M s)
    (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (fun o => ind (H.redirect d M L a j q S o)) ≤ 1 := by
  by_cases he : ∃ o ∈ ascent (H.sourceBook L a) q, H.redirect d M L a j q S o=true
  · obtain ⟨o,ho,hr⟩ := he
    rw [rs_single (t.joined.ascent_simple q) ho]
    · exact ind_le _
    intro u hu hd
    have hn := Bool.eq_false_iff.mpr fun h' => hd (t.large_unique h hq hu ho
      (t.redirect_large h hq hu h') (t.redirect_large h hq ho hr))
    simp [hn]
  rw [rs_eq_zero (fun o ho => show ind (H.redirect d M L a j q S o)=0 from
    if_neg (fun h' => he ⟨o,ho,h'⟩))]
  decide +kernel
end ConstrainedForest.Instance.TrailSystem

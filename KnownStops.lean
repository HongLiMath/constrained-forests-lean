import TraceKnown
/-! The stops and the middle of their corridor are known before the representative at the parent is drawn. -/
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
    (wc : H.SameBelow L a o.child S S') (wp : H.SameBelow L a o.parent.top S S') (h : H.Arena d M s)
include t t' wc h

omit h in
theorem ports (ha : IsBlock H.P (H.sourceBook L a) o.child)
    (hq : q ∈ H.ordList L a) (hs : sub q.top o.child) (b : Bool) :
    H.port d M o (H.splitLabel d M L a S q) b =
    H.port d M o (H.splitLabel d M L a S' q) b := by
  rw [port,port,wc.side t t' ha hq hs b]

omit h in
theorem smaller (ha : IsBlock H.P (H.sourceBook L a) o.child)
    (hq : q ∈ H.ordList L a) (hs : sub q.top o.child) :
    H.minPort d M o (H.splitLabel d M L a S q) =
    H.minPort d M o (H.splitLabel d M L a S' q) := by
  rw [minPort,minPort,wc.ports t t' ha hq hs false,wc.ports t t' ha hq hs true]

omit h in
theorem twins (ha : IsBlock H.P (H.sourceBook L a) o.child)
    (hq : q ∈ H.ordList L a) (hs : sub q.top o.child) :
    H.twin d M L a S o.child q=H.twin d M L a S' o.child q := by
  rw [twin,twin,wc.side t t' ha hq hs false,wc.side t t' ha hq hs true]

theorem direct (ha : IsBlock H.P (H.sourceBook L a) o.child)
    (hq : q ∈ H.ordList L a) (hs : sub q.top o.child) (j : Nat) :
    H.redirect d M L a j q S o=H.redirect d M L a j q S' o := by
  rw [redirect,redirect,wc.smaller t t' ha hq hs,wc.trace t t' h ha hq hs]

theorem central (ha : IsBlock H.P (H.sourceBook L a) o.child) (j : Nat) :
    H.center d M L a j S o=H.center d M L a j S' o := by
  have he : H.stops d M L a j S o=H.stops d M L a j S' o := by
    apply List.filter_congr
    intro q hq
    by_cases hc : coveredBy q.top o.child=true
    · rw [wc.direct t t' h ha hq (covered_iff.mp hc) j,wc.twins t t' ha hq (covered_iff.mp hc)]
    simp [hc]
  rw [center,center,←he]
  exact wc.middle t t' ha fun _ hq => ⟨(stops_iff.mp hq).1,(stops_iff.mp hq).2.1⟩

omit wc in
include wp in
theorem weight (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q) (j : Nat) :
    H.realWeight d M L a j q S o=H.realWeight d M L a j q S' o := by
  obtain ⟨hr,ha,hs⟩ := ascent_iff.mp ho
  have hu := wp.subset (t.joined.step_sub (List.mem_filter.mp ho).1)
  have hb : IsBlock H.P (H.sourceBook L a) o.child := .inr ⟨_,hr,ha⟩
  simp only [realWeight,progressAt,largeAt,hu.trace t t' h hb hq hs,
    wp.trace t t' h (t.joined.is_block hr) hq (t.joined.step_top ho)]

end SameBelow
end ConstrainedForest.Instance.TrailSystem

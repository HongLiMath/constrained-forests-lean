import BrightCuts
/-! The reattachment test and the corresponding initial family of stops. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def stops := (H.ordList L a).filter fun v =>
  coveredBy v.top o.child && H.redirect d M L a j v S o && H.twin d M L a S o.child v
def posts := (rises (H.sourceBook L a)).filter fun w => !(H.stops d M L a j S w).isEmpty
def stopPrice := rs (H.stops d M L a j S o) Branch.p
def tip (b : Bool) := H.pole d M L a S o.child (H.stops d M L a j S o) b
def center := H.midLane d M L a S o.child (H.stops d M L a j S o)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

theorem stops_iff : q ∈ H.stops d M L a j S o ↔
    q ∈ H.ordList L a ∧ sub q.top o.child ∧ H.redirect d M L a j q S o=true ∧
      H.twin d M L a S o.child q=true := by
  simp [stops,covered_iff,and_assoc]

theorem stops_simple (t : H.Sampled d M L a W S) :
    (H.stops d M L a j S o).Nodup := t.ord_distinct.filter _

theorem post_iff : o ∈ H.posts d M L a j S ↔ o ∈ rises (H.sourceBook L a) ∧
    ∃ q, q ∈ H.stops d M L a j S o := by
  simp only [posts,List.mem_filter,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  exact and_congr_right fun _ =>
    ⟨List.exists_mem_of_ne_nil _, fun ⟨_,hq⟩ he => by rw [he] at hq;contradiction⟩

theorem stop_rise (ho : o ∈ rises (H.sourceBook L a)) (hq : q ∈ H.stops d M L a j S o) :
    o ∈ ascent (H.sourceBook L a) q :=
  ascent_iff.mpr ⟨(rises_iff.mp ho).1,(rises_iff.mp ho).2,(stops_iff.mp hq).2.1⟩

theorem stop_ord (ho : o ∈ rises (H.sourceBook L a)) (hq : q ∈ H.stops d M L a j S o) :
    o.parent ∈ H.ordList L a :=
  ordinary_iff.mpr ⟨(rises_iff.mp ho).1,(redirect_iff.mp (stops_iff.mp hq).2.2.1).1⟩

theorem post_ord (ho : o ∈ H.posts d M L a j S) : o.parent ∈ H.ordList L a := by
  obtain ⟨hr,_,hq⟩ := post_iff.mp ho
  exact stop_ord hr hq

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s)
theorem bright_stops (ho : o ∈ rises (H.sourceBook L a)) (j : Nat) :
    H.Bright d M L a j S o.child (H.stops d M L a j S o) := by
  refine ⟨Layout.child_block ho,?_⟩
  intro q hq
  obtain ⟨hv,hs,hr,hu⟩ := stops_iff.mp hq
  exact ⟨hv,hs,(redirect_iff.mp hr).2.1,hu⟩

include t h
theorem stop_once (ho : o ∈ rises (H.sourceBook L a)) (ho' : o' ∈ rises (H.sourceBook L a))
    (hq : q ∈ H.stops d M L a j S o) (hr : q ∈ H.stops d M L a j S o') : o=o' := by
  have hv := (stops_iff.mp hq).1
  have he := stop_rise ho hq
  have hf := stop_rise ho' hr
  exact t.large_unique h hv he hf (t.redirect_large h hv he (stops_iff.mp hq).2.2.1)
    (t.redirect_large h hv hf (stops_iff.mp hr).2.2.1)
end Sampled
end ConstrainedForest.Instance.TrailSystem

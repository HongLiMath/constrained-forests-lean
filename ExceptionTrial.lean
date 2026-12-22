import ExceptionHit
/-! All clean exceptions on one tree share a single five-color deletion trial. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def cleanExceptions := (H.exceptionList d M L a j S).filter fun w => H.cleanKids d M L a S w.parent
def exceptionTargets := (H.cleanExceptions d M L a j S).flatMap (H.stops d M L a j S)
def exceptionTrial := H.colorGraph d M L a S (H.exceptionGraph d M L a j S)
  (H.exceptionTargets d M L a j S)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi

variable {E : List (Rise I.n)}
omit hi in
theorem stops_subfamily (hd : E.Nodup) (he : InSet (rises (H.sourceBook L a)) E) (j : Nat) :
    Subfamily (H.ordList L a) (E.flatMap (H.stops d M L a j S)) := by
  refine ⟨nodup_flat hd (fun _ _ => stops_simple t) ?_,?_⟩
  · exact fun _ ho _ hv _ hq hr => t.stop_once h (he _ ho) (he _ hv) hq hr
  intro q hq
  obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp hq
  exact (stops_iff.mp hh).1

theorem exceptional_witness (hq : q ∈ H.exceptionTargets d M L a j S) :
    ∃ o, H.PairWitness d M L a S (H.exceptionGraph d M L a j S) q o := by
  obtain ⟨o,ho,hm⟩ := List.mem_flatMap.mp hq
  obtain ⟨he,hc⟩ := List.mem_filter.mp ho
  have hr := (List.mem_filter.mp he).1
  have hh := (post_bright hr).lit.valid _ hm
  exact ⟨o,hh.1,stop_rise (post_iff.mp hr).1 hm,post_ord hr,hc,hh.2.2,t.exception_hit h hi he hm⟩

include ht in
theorem exception_save (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.exceptionTrial d M L a j S)) :
    rs (H.cleanExceptions d M L a j S) (H.stopPrice d M L a j S) ≤
      15*(H.baseGap d L a S C F + rs (H.exceptionGraph d M L a j S) (H.roadFee d)) := by
  have hs : InSet (rises (H.sourceBook L a)) (H.cleanExceptions d M L a j S) :=
    fun _ ho => (post_iff.mp (List.mem_filter.mp (List.mem_filter.mp ho).1).1).1
  have hu := t.stops_subfamily h ((t.exceptional_simple j).filter _) hs j
  have he := t.save_five h hi ht h.placed.nonneg hf hc (t.exception_supported h hi j)
    hu.unique (fun _ hq => t.exceptional_witness h hi hq)
  rw [exceptionTargets,rs_flat] at he
  exact he

end Sampled
end ConstrainedForest.Instance.TrailSystem

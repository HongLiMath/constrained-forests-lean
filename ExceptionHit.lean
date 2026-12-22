import ExceptionGraph
/-! Choose the end opposite the parent representative. Its minimum-price link witnesses the stopped edge. -/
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

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi

theorem tip_in_side (ho : o ∈ H.posts d M L a j S) (hq : q ∈ H.stops d M L a j S o)
    (b : Bool) : ∃ c, sub (H.tip d M L a j S o c) (wing o.child (H.splitLabel d M L a S q) b) := by
  obtain ⟨u,h1,h2⟩ := t.tip_split h hi ho hq
  by_cases he : b=u
  · subst b;exact ⟨true,h1⟩
  have hf : b=(!u) := by cases b <;> cases u <;> first | rfl | contradiction
  rw [hf]
  exact ⟨false,h2⟩

theorem exception_hit (ho : o ∈ H.exceptionList d M L a j S)
    (hq : q ∈ H.stops d M L a j S o) :
    H.WitnessAt d M L a S (H.exceptionGraph d M L a j S) q o.parent.top := by
  have hh := (List.mem_filter.mp ho).1
  have hr := post_ord hh
  have hl := t.ord_legal hr
  obtain ⟨b,hb⟩ := t.tip_in_side h hi hh hq (!(H.splitLabel d M L a S q (repEdge M S o.parent).1))
  let e := H.tipLink d M L a j S o b
  have hx : e ∈ H.exceptionBuys d M L a j S :=
    List.mem_flatMap.mpr ⟨o,ho,by cases b <;> simp [tipBuy,e]⟩
  obtain ⟨he,hc⟩ := t.tip_link h hi hh b
  have ha : e.localAt o.parent=true := (List.mem_filter.mp he).2
  obtain ⟨_,_,hu,hv,_⟩ := end_info M hl ha
  refine ⟨graphEnd (ends M) e,List.mem_map.mpr ⟨_,hx,rfl⟩,hu,hv,?_⟩
  rw [link_test hl ha]
  obtain ⟨h1,h2,_⟩ := stops_iff.mp hq
  unfold Link.across
  rw [t.opposite_link h1 hr (post_kid hh) h2 rfl (p:=e.src) (l:=e.dst) ha]
  exact port_inclusion hl (t.ord_len hr) (post_kid hh) hb (wing_sub _ _ _) ha hc
#print axioms exception_hit

end Sampled
end ConstrainedForest.Instance.TrailSystem

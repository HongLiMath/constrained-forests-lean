import ParentInBlock
/-! Every sampled edge crossing a block comes from a genuine local source, never a tip star. -/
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
include t

theorem across_graph (hr : r ∈ H.sourceBook L a) (he : e ∈ S r) (A : I.Cut) :
    e.across A = straddles A (graphEnd (ends M) e) := by
  obtain ⟨hx,hy,_⟩ := end_info M (t.joined.member _ hr).2.1 (List.mem_filter.mp (t.on_source hr he)).2
  rw [Link.across,hx,hy]
  rfl

theorem cross_origin (ha : IsBlock H.P (H.sourceBook L a) A)
    (hi : i ∈ H.sampleTree d M L a S) (hx : straddles A i=true) :
    ∃ r ∈ H.sourceBook L a, ∃ e ∈ S r, e.across A=true ∧ i=graphEnd (ends M) e := by
  have hz (B : I.Cut) (hb : IsBlock H.P (H.sourceBook L a) B)
      (ht : i ∈ atTip (H.coarseBott d) B) : False :=
    Bool.noConfusion ((t.joined.no_tip_cross ha hb ht).symm.trans hx)
  rcases List.mem_append.mp hi with ht | hrest
  · exact False.elim (hz _ (.inl rfl) ht)
  obtain ⟨r,hr,hv⟩ := List.mem_flatMap.mp hrest
  rcases List.mem_append.mp hv with hlink|ht
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hlink
    exact ⟨r,hr,e,he,(t.across_graph hr he A).trans hx,rfl⟩
  obtain ⟨B,hb,ht⟩ := List.mem_flatMap.mp ht
  exact False.elim (hz B (.inr ⟨_,hr,hb⟩) ht)

theorem parent_cross (hq : q ∈ H.ordList L a) (ha : A ∈ q.kids) :
    straddles A (repEdge M S q)=true :=
  straddles_eq.mpr (binary_port (t.ord_legal hq) (t.ord_len hq) ha (t.rep_owner hq))

theorem sampled_rep (hq : q ∈ H.ordList L a) (he : e ∈ S q) :
    graphEnd (ends M) e=repEdge M S q := by
  have hv : graphEnd (ends M) e ∈ localEdges M S q := List.mem_map.mpr ⟨e,he,rfl⟩
  rw [t.sole hq] at hv
  exact List.mem_singleton.mp hv

end Sampled
end ConstrainedForest.Instance.TrailSystem

import ChildFloor
/-! A partner's price and, for a regional partner, each crossing ticket cover the parent price. -/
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

omit t in
theorem exists_link (hp : 0 < H.sourceCut d M r A) :
    ∃ e ∈ H.localList d M r, e.across A=true := by
  rw [sourceCut_sum] at hp
  obtain ⟨e,he,hu⟩ := rs_pos hp
  refine ⟨e,he,?_⟩
  cases he' : e.across A with
  | true => rfl
  | false =>
    rw [he',show ind false=0 by rfl,Rat.mul_zero] at hu
    exact False.elim (Rat.lt_irrefl hu)

theorem crossing_floor (ho : o ∈ H.posts d M L a j S) (hr : r ∈ H.sourceBook L a)
    (he : e ∈ H.localList d M r) (hx : e.across o.child=true) : o.parent.p ≤ e.price H d := by
  have hp := (t.prepared.plan.regional_fee hr (e:=e) (List.mem_filter.mp he).2).1
  obtain ⟨hm,hl,_⟩ := t.joined.member _ hr
  obtain ⟨x,y,A,B,hx',hy',ha,hb,_,hu,hv⟩ := hl.endpoints (List.mem_filter.mp he).2
  unfold Link.price at hp ⊢
  unfold Link.across at hx
  rw [hx',hy'] at hp hx ⊢
  exact t.prepared.history.child_floor (t.original_ord (post_ord ho)).1 (post_kid ho)
    (hm x (hl.below _ ha _ hu)) (hm y (hl.below _ hb _ hv)) hp (bne_iff_ne.mp hx)

theorem supporter_price (ho : o ∈ H.posts d M L a j S)
    (hr : H.Supporter d M L a j S o r) (hv : r ∈ H.ordList L a) : o.parent.p ≤ r.p := by
  obtain ⟨e,he,hx⟩ := exists_link (lt_le (heavy_pos j) hr.large)
  have hh := t.crossing_floor ho hr.source he hx
  rwa [(t.prepared.plan.active_fee hr.source (ordinary_iff.mp hv).2 (e:=e)
    (List.mem_filter.mp he).2).1] at hh

end Sampled
end ConstrainedForest.Instance.TrailSystem

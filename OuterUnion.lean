import ServiceLanding
/-! The union of the visible outer piece and the first requested wing is an eligible deletion cut. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

def nearHead := if H.rootFlag d M L a j S o.parent then o.parent else H.lead d M L a j o
def outerUnion (v q : Branch I.n) :=
  cup (H.offPiece d M L a S o v) (H.requestWing d M L a j S o q true)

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

omit t h hi in
theorem near_key (ho : o ∈ H.nearPosts d M L a j S) :
    let v := H.nearHead d M L a j S o
    H.Partners d M L a j o v (H.mate d M L a j o v) ∧ v ∈ H.visible d M L a j S := by
  obtain ⟨hm,he⟩ := near_iff.mp ho
  have hh := retained_main hm
  unfold nearTop at he
  dsimp only [nearHead]
  split
  next ht =>
    exact ⟨(served hm).mp (partner_member hh),List.mem_filter.mpr ⟨(serving_ord hm hh).1,ht⟩⟩
  next ht =>
    have hp := partner_swap hh
    exact ⟨(served hm).mp (partner_member hp),List.mem_filter.mpr ⟨(serving_ord hm hp).1,
      (Bool.or_eq_true _ _).mp he |>.resolve_left ht⟩⟩

omit h hi in
theorem outer_cross (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o v r)
    (hq : q ∈ H.stops d M L a j S o) : straddles (H.outerUnion d M L a j S o v q) (repEdge M S q)=true := by
  have hm := (stops_iff.mp hq).1
  have hs := (stops_iff.mp hq).2.1
  have hd := t.off_disjoint ho hp
  simpa only [outerUnion,straddles,cup,hd _ (hs _ (t.rep_nodes hm).1),
    hd _ (hs _ (t.rep_nodes hm).2),Bool.false_or] using t.request_cross hq true

omit h hi in
theorem outer_old (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o v r)
    (hq : q ∈ H.stops d M L a j S o) (he : i ∈ H.sampleTree d M L a S)
    (hx : straddles (H.outerUnion d M L a j S o v q) i=true) :
    i=repEdge M S q ∨ ∃ w ∈ [v,r], i=repEdge M S w := by
  by_cases hh : straddles (H.offPiece d M L a S o v) i=true
  · exact .inr ⟨v,List.mem_cons_self,t.outer_boundary (serving_ord ho hp).1 he hh⟩
  have hg : straddles (H.requestWing d M L a j S o q true) i=true := by
    apply straddles_eq.mpr
    intro hn
    apply straddles_eq.mp hx
    rw [outerUnion,cup,cup,hn,Classical.byContradiction (mt straddles_eq.mpr hh)]
  rcases t.request_boundary ho hq he hg with hv|⟨w,hm,hw⟩
  · exact .inl hv
  exact .inr ⟨w,((server_pair ho hp).2 w).mp hm,hw⟩

theorem outer_degree (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o v r)
    (hv : v ∈ H.visible d M L a j S) (hq : q ∈ H.stops d M L a j S o) :
    H.bar d M (H.outerUnion d M L a j S o v q) ≤ 5 := by
  have hs := Bright.inside (request_mem hq true)
  exact union_degree h (disj_symm (fun x hx => t.off_disjoint ho hp x (hs x hx)))
    (t.bright_degree h hi (t.visible_bright j) (flank_iff.mpr ⟨v,hv,_,rfl⟩))
    (t.bright_degree h hi (post_bright (retained_post ho)) (request_mem hq true))

end Sampled
end ConstrainedForest.Instance.TrailSystem

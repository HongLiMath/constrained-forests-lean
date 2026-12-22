import FarPlan
/-! One child is constant on every requested wing. Two wings at the same end have zero symmetric difference. -/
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

variable {π : Edge I.Vertex → Bool} {B₁ B₂ B₃ B₄ : Bid I} {m₁ m₂ : Law (Bid I)}

variable {σ σ' : Rise I.n → Bool} {U₀ V₀ : Bool → I.Cut}

variable {A₁ : Trades I (Branch I.n)} {op : Law (Move I)} {δ : Bool} {o₁ o₂ : Rise I.n}

variable {θ : Branch I.n → Rise I.n → Bool} {Ω : Branch I.n → Law (Move I)}

def QuietChild (r : Branch I.n) (X : I.Cut) := ∃ U ∈ r.kids, Constant (verts U) X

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

omit h hi in
theorem wing_quiet (hr : r ∈ H.ordList L a) (ho : o ∈ H.posts d M L a j S)
    (hq : q ∈ H.stops d M L a j S o) (b : Bool) :
    QuietChild r (H.requestWing d M L a j S o q b) := by
  have hv := (ordinary_iff.mp hr).1
  by_cases ht : sub r.top o.child
  · obtain ⟨U,hu,V,hw,hn,_⟩ := t.child_colors hr
    have he : ∃ B ∈ r.kids, ¬sub q.top B := by
      by_cases hs : sub q.top U
      · refine ⟨_,hw,fun hf => ?_⟩
        obtain ⟨x,hx⟩ := (t.ord_legal (stops_iff.mp hq).1).nonempty
        exact hn ((t.ord_legal hr).separate _ hu _ hw x (hs _ hx) (hf _ hx))
      exact ⟨_,hu,hs⟩
    obtain ⟨B,hb,hc⟩ := he
    have hz := t.away_constant (stops_iff.mp hq).1 (.inr ⟨r,hv,hb⟩) hc
    have hh := sub_trans ((t.ord_legal hr).below _ hb) ht
    refine ⟨_,hb,?_⟩
    intro x hx y hy
    rw [requestWing,wing,wing,hh _ (mem_verts.mp hx),hh _ (mem_verts.mp hy),hz _ hx _ hy]
  obtain ⟨B,hb,he⟩ := t.disjoint_child hr (t.upstream_of_external (post_bright ho).block hv ht)
  refine ⟨_,hb,?_⟩
  intro x hx y hy
  simp [requestWing,wing,he _ (mem_verts.mp hx),he _ (mem_verts.mp hy)]

theorem same_end (ho : o ∈ H.posts d M L a j S) (hq : q ∈ H.stops d M L a j S o)
    (hr : r ∈ H.stops d M L a j S o) (b : Bool) :
    let X := H.requestWing d M L a j S o q b
    let Y := H.requestWing d M L a j S o r b
    sub X Y ∨ sub Y X := by
  have hs := ((post_bright ho).line t h).path t h hi
  have hu := t.end_orientation h hi ho hq b
  have hv := t.end_orientation h hi ho hr b
  rcases hs.compatible _ (request_mem hq b) _ (request_mem hr b) with he|he|he|he
  · exact .inl he
  · exact .inr he
  · obtain ⟨x,hx⟩ := t.tip_live h hi ho b
    exact False.elim (Bool.noConfusion ((he _ (hu.1 _ hx)).symm.trans (hv.1 _ hx)))
  obtain ⟨x,hx⟩ := t.tip_live h hi ho (!b)
  have ht := t.tip_sub h hi ho _ _ hx
  rw [←he,cup,hu.2 _ hx,hv.2 _ hx] at ht
  contradiction

include ht in
theorem same_zero (ho : o ∈ H.posts d M L a j S) (hq : q ∈ H.stops d M L a j S o)
    (hr : r ∈ H.stops d M L a j S o) (b : Bool) :
    H.need (mixCut (H.requestWing d M L a j S o q b) (H.requestWing d M L a j S o r b))=false := by
  have hu := request_mem hq b
  have hv := request_mem hr b
  have hw := post_bright ho
  have hp := t.joined.subset_block hw.block
  rcases t.same_end h hi ho hq hr b with hs|hs
  · rw [mix_nested hs]
    exact need_zero (sub_trans (diff_sub_left _ _) (sub_trans (Bright.inside hv) hp))
      (hw.between t h hi ht hu hv hs)
  rw [mix_comm,mix_nested hs]
  exact need_zero (sub_trans (diff_sub_left _ _) (sub_trans (Bright.inside hu) hp))
    (hw.between t h hi ht hv hu hs)

end Sampled
end ConstrainedForest.Instance.TrailSystem

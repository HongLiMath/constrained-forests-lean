import WingBoundary
/-! Orient a newly selected edge towards the end piece it enters. An edge entering the opposite end misses the requested wing. -/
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

theorem flip_link (hr : r ∈ H.ordList L a) (he : r.owns (some x) (some z)=true) :
    r.owns (some z) (some x)=true := by
  have hl := t.ord_legal hr
  obtain ⟨u,v,A,B,hx,hz,ha,hb,hn,h1,h2⟩ := hl.endpoints he
  cases hx;cases hz
  exact hl.owns_of hb ha (Ne.symm hn) h2 h1

theorem straddle_order (hr : r ∈ H.ordList L a) (he : r.owns (some i.1) (some i.2)=true)
    (hx : straddles U i=true) :
    ∃ x z, r.owns (some x) (some z)=true ∧ U x=true ∧
      (i=(x,z) ∨ i=(z,x)) := by
  cases h1 : U i.1 with
  | true => exact ⟨_,_,he,h1,.inl rfl⟩
  | false =>
    have hz : U i.2=true := by
      cases h2 : U i.2 <;> simp [straddles,h1,h2] at hx ⊢
    exact ⟨_,_,t.flip_link hr he,hz,.inr rfl⟩

theorem outside_request (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v)
    (he : r.owns (some x) (some z)=true) (hx : o.child x=true) : o.child z=false := by
  have ha := t.upstream_of_external (post_bright (retained_post ho)).block
    (ordinary_iff.mp (serving_ord ho hp).1).1 (superior_iff.mp (t.serving_senior ho hp)).2
  exact Bool.eq_false_iff.mpr (ha _ _ he hx)

include h hi in
theorem miss_opposite (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v)
    (hq : q ∈ H.stops d M L a j S o) (he : r.owns (some x) (some z)=true)
    (hx : H.tip d M L a j S o (!b) x=true) :
    H.requestWing d M L a j S o q b x=false ∧ H.requestWing d M L a j S o q b z=false := by
  have ha := retained_post ho
  have hz := t.outside_request ho hp he (t.tip_sub h hi ha _ _ hx)
  exact ⟨(t.end_orientation h hi ha hq b).2 _ hx,by simp [requestWing,wing,hz]⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem

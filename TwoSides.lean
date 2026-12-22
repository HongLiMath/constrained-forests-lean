import ServerSet
/-! A primary representative is constant on all claimed sides. The secondary representative crosses every one. -/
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

variable {ν : Law (Move I)} {P₀ : Move I → Bool}

variable {π' : Edge I.Vertex → Bool}

def Reaches (r : Branch I.n) (σ : Rise I.n → Bool) (i : Edge I.Vertex) : Prop :=
  ∀ o ∈ H.inbox d M L a j S r, straddles (H.tip d M L a j S o (σ o)) i=true

def CrossZero (r : Branch I.n) (σ : Rise I.n → Bool) : Prop :=
  ∀ o ∈ H.inbox d M L a j S r, ∀ u ∈ H.inbox d M L a j S r, o≠u →
  ∀ q ∈ H.stops d M L a j S o, ∀ v ∈ H.stops d M L a j S u,
    H.need (mixCut (H.requestWing d M L a j S o q (σ o)) (H.requestWing d M L a j S u v (σ u)))=false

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

theorem main_stays (hr : r ∈ H.ordList L a) (he : r.owns (some i.1) (some i.2)=true)
    (hc : H.Reaches d M L a j S r (fun o => !(σ o)) i) (hq : q ∈ H.tasks d M L a j S r) :
    H.claimSide d M L a j S r σ q i.1=H.claimSide d M L a j S r σ q i.2 := by
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  rw [t.claim_eq h ho hq]
  obtain ⟨x,z,hz,hx,hh⟩ := t.straddle_order hr he (hc o ho)
  have hy := t.miss_opposite h hi (in_kept ho) (in_partner ho) hq hz hx
  rcases hh with rfl | rfl <;> simp only [hy.1,hy.2]

theorem second_crosses (hr : r ∈ H.ordList L a) (he : r.owns (some i.1) (some i.2)=true)
    (hc : H.Reaches d M L a j S r σ i) (hq : q ∈ H.tasks d M L a j S r) :
    straddles (H.claimSide d M L a j S r σ q) i=true := by
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  rw [t.claim_eq h ho hq]
  obtain ⟨x,z,hz,hx,hh⟩ := t.straddle_order hr he (hc o ho)
  have hu := in_kept ho
  have hp := retained_post hu
  have hv := t.outside_request hu (in_partner ho) hz (t.tip_sub h hi hp _ _ hx)
  have hy := (t.end_orientation h hi hp hq (σ o)).1 _ hx
  have hh' : H.requestWing d M L a j S o q (σ o) z=false := by simp [requestWing,wing,hv]
  rcases hh with rfl | rfl <;> simp [straddles,hy,hh']

include ht in
theorem cross_suffices (he : H.CrossZero d M L a j S r σ)
    (hq : q ∈ H.tasks d M L a j S r) (hv : v ∈ H.tasks d M L a j S r) :
    H.need (mixCut (H.claimSide d M L a j S r σ q) (H.claimSide d M L a j S r σ v))=false := by
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨o',hd,hv⟩ := List.mem_flatMap.mp hv
  rw [t.claim_eq h ho hq,t.claim_eq h hd hv]
  by_cases hn : o=o'
  · subst o'; exact t.same_zero h hi ht (retained_post (in_kept ho)) hq hv _
  exact he _ ho _ hd hn _ hq _ hv

end Sampled
end ConstrainedForest.Instance.TrailSystem

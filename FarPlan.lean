import FarCounts
/-! The side associated to a request is computed using the unique requesting block for its edge. -/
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

def claimSide (r : Branch I.n) (σ : Rise I.n → Bool) (q : Branch I.n) : I.Cut :=
  fun x => (H.inbox d M L a j S r).any fun o =>
    decide (q ∈ H.stops d M L a j S o) && H.requestWing d M L a j S o q (σ o) x

def farPlan (θ : Branch I.n → Rise I.n → Bool) (Ω : Branch I.n → Law (Move I)) :
    Trades I (Branch I.n) where
  slots := H.principals d M L a j S
  used := H.team d M L a j S
  wanted := H.tasks d M L a j S
  sideAt := fun r => H.claimSide d M L a j S r (θ r)
  law := Ω
  blank := zeroMove M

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
theorem inbox_rise (ho : o ∈ H.inbox d M L a j S r) : o ∈ rises (H.sourceBook L a) :=
  (post_iff.mp (retained_post (in_kept ho))).1

omit hi in
theorem claim_eq (ho : o ∈ H.inbox d M L a j S r) (hq : q ∈ H.stops d M L a j S o)
    (σ : Rise I.n → Bool) :
    H.claimSide d M L a j S r σ q = H.requestWing d M L a j S o q (σ o) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [claimSide,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨o',hd,hr,hx⟩
    have he := t.stop_once h (inbox_rise ho) (inbox_rise hd) hq hr
    subst o';exact hx
  exact fun hx => ⟨_,ho,hq,hx⟩

theorem far_organized (hj : j ∈ levels) :
    Organization H L a (H.farPlan d M L a j S θ Ω) := by
  refine ⟨t.principal_simple j,fun r hr => ⟨t.team_simple h hi hj r,team_member hr⟩,?_,?_,?_⟩
  · intro r _
    exact t.stops_subfamily h (t.inbox_simple r j) (fun _ ho => inbox_rise ho) j
  · intro r _ q hq
    obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
    exact t.task_apart h hi hj ho hq
  intro r _ v _ q hq hq'
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨o',hd,hq'⟩ := List.mem_flatMap.mp hq'
  have he := t.stop_once h (inbox_rise ho) (inbox_rise hd) hq hq'
  subst o'
  exact clash_iff.mpr ⟨r,team_head r,team_server hd (inbox_iff.mp ho).2⟩

theorem claim_degree (hq : q ∈ H.tasks d M L a j S r) (σ : Rise I.n → Bool) :
    H.bar d M (H.claimSide d M L a j S r σ q) ≤ 5 := by
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  rw [t.claim_eq h ho hq]
  exact Rat.le_trans (t.bright_degree h hi (post_bright (retained_post (in_kept ho)))
    (request_mem hq _)) (by decide +kernel)

end Sampled
end ConstrainedForest.Instance.TrailSystem

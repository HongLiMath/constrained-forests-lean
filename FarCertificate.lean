import FarRules
/-! Full teams satisfying the local rules yield measured exchanges and stable bridge cuts. -/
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

omit hi in
theorem far_protects (hm : H.PartialMove d M L a j S r (θ r) (H.team d M L a j S r) m)
    (hq : q ∈ H.tasks d M L a j S r) :
    Trades.Protected H d M L a S (H.farPlan d M L a j S θ Ω) r m q := by
  refine ⟨?_,hm.safe _ hq,?_,paired_rule hm.paired hq⟩
  · intro i he hx
    obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
    change straddles (H.claimSide d M L a j S r (θ r) q) i=true at hx
    rw [t.claim_eq h ho hq] at hx
    rcases t.request_boundary (in_kept ho) hq he hx with he'|⟨v,hv,he'⟩
    · exact .inl he'
    exact .inr ⟨_,team_server ho hv,he'⟩
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  simp only [farPlan,t.claim_eq h ho hq]
  exact t.request_cross hq _

theorem far_measured (hj : j ∈ levels)
    (hu : ∀ r ∈ H.principals d M L a j S,
      H.PartialRule d M L a j S r (θ r) (H.team d M L a j S r) (Ω r)) :
    Measured H d M L a S (H.farPlan d M L a j S θ Ω) j rent := by
  refine ⟨⟨t.far_organized h hi hj,fun r hr => (hu r hr).valid,?_,?_⟩,
    fun r _ => t.team_short h hi hj r,t.total_usage h hi hj,
    fun r _ _ hq => t.claim_degree h hi hq (θ r),?_,fun r hr => (hu r hr).fee⟩
  · intro r hr m hm
    have h1 := (hu r hr).sound m hm
    exact ⟨h1.valid,h1.actual,h1.realizes,h1.nonneg,h1.budget⟩
  · exact fun r hr _ hm _ hq => t.far_protects h ((hu r hr).sound _ hm) hq
  intro r _ q hq v hv _ _
  apply (hu v hv).traffic (H.claimSide d M L a j S r (θ r) q)
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  rw [t.claim_eq h ho hq]
  exact t.wing_quiet (List.mem_filter.mp hv).1 (retained_post (in_kept ho)) hq _

end Sampled
end ConstrainedForest.Instance.TrailSystem

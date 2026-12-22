import EnrollRule
/-! The other server enters the primary tip and cannot enter the block of a different request. -/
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

theorem mate_safe (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (he : (H.mate d M L a j o r).owns (some i.1) (some i.2)=true)
    (hc : straddles (H.tip d M L a j S o (!(σ o))) i=true) (hq : q ∈ H.tasks d M L a j S r) :
    H.claimSide d M L a j S r σ q i.1=H.claimSide d M L a j S r σ q i.2 := by
  have hu := in_kept ho
  have hp := partner_swap (in_partner ho)
  obtain ⟨x,z,hz,hx,hh⟩ := t.straddle_order (serving_ord hu hp).1 he hc
  obtain ⟨o',hd,hq⟩ := List.mem_flatMap.mp hq
  rw [t.claim_eq h hd hq]
  by_cases hn : o=o'
  · subst o'
    have h' := t.miss_opposite h hi hu hp hq hz hx
    rcases hh with rfl|rfl <;> simp only [h'.1,h'.2]
  have hm := t.tip_sub h hi (retained_post hu) _ _ hx
  have h1 := t.inbox_apart h hi hj ho hd hn _ hm
  have h2 := t.mate_clear h hi hj ho hd hn hz hm
  rcases hh with rfl|rfl <;> simp [requestWing,wing,h1,h2]

end Sampled
end ConstrainedForest.Instance.TrailSystem

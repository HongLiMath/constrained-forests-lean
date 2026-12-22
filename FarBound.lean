import FarCertificate
/-! Counting both requests yields the required 0.51 times the complementary price, plus the prescribed error. -/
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

theorem far_estimate (hj : j ∈ levels) (hf : H.TrailBound d)
    (hu : ∀ r ∈ H.principals d M L a j S,
      H.PartialRule d M L a j S r (θ r) (H.team d M L a j S r) (Ω r))
    (hg : H.baseGap d L a S C F ≤ uPower 35*W)
    (ha : let A := H.farPlan d M L a j S θ Ω
          let g := A.fix (frequency j)
          Assessed H d C F (oldPart H d M L a S A g) (A.paid g)) :
    rs (H.farPosts d M L a j S) (H.stopPrice d M L a j S) ≤
      (51/100)*H.escapeCost d M L a j S+uPower 20*W := by
  have he := (t.far_measured h hi hj hu).gain h t hi hj hf hg ha
  simp only [farPlan,t.task_count] at he
  unfold rent at he
  rw [rs_smul,fraction_scale 1005 1000 (by decide +kernel)] at he
  exact (show ∀ x y z v s : Rat, 999*(2*x) ≤ 1005*y+2*s → y≤z → 0≤z → 0≤s →
    100*v=51*z → x≤v+s by intros;grind) _ _ _ _ _ he (t.principal_budget j) (t.escape_nn j)
      (Rat.mul_nonneg (up_nn _) (Rat.le_of_lt hi.positive)) (fraction_scale 51 100 (by decide +kernel) _)
#print axioms far_estimate

end Sampled
end ConstrainedForest.Instance.TrailSystem

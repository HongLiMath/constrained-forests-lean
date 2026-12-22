import RootPrices
/-! All retained requests next to a visible edge have small aggregate value. -/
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

variable {A₀ : Trades I (Rise I.n)} {π' : Edge I.Vertex → Bool} (hf : H.TrailBound d)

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
include t h hi ht hf

theorem root_measured (hj : j ∈ levels) :
    Measured H d M L a S (H.rootMoves d M L a j S) j (fun _ => 0) := by
  refine ⟨t.root_correct hf h hi ht hj,fun _ _ => by exact Nat.le_succ 2,t.root_uses h hi hj,?_,?_,?_⟩
  · intro o ho q hq
    exact t.outer_degree h hi (near_iff.mp ho).1 (near_key ho).1 (near_key ho).2 hq
  · intro o _ q _ k hk _ _
    obtain ⟨u,w⟩ := t.root_bids hf h hi hj hk
    exact pair_traffic h rfl (partner_apart (near_key hk).1) u w _
  intro k hk
  obtain ⟨u,w⟩ := t.root_bids hf h hi hj hk
  have hp := (near_key hk).1
  have hg := (near_iff.mp hk).1
  exact t.pair_expense h (serving_ord hg hp).1 (serving_ord hg (partner_swap hp)).1 u w

theorem root_estimate (hj : j ∈ levels)
    (hg : H.baseGap d L a S C F ≤ uPower 35*W)
    (ha : let A := H.rootMoves d M L a j S
          let g := A.fix (frequency j)
          Assessed H d C F (oldPart H d M L a S A g) (A.paid g)) :
    rs (H.nearPosts d M L a j S) (H.stopPrice d M L a j S) ≤ uPower 20*W := by
  have he := (t.root_measured hf h hi ht hj).gain h t hi hj hf hg ha
  rw [rs_zero] at he
  exact (show ∀ x y : Rat, 0≤y → 999*x ≤ 1000*0+2*y → x≤y by intros;grind)
    _ _ (Rat.mul_nonneg (up_nn _) (Rat.le_of_lt hi.positive)) he
#print axioms root_estimate

end Sampled
end ConstrainedForest.Instance.TrailSystem

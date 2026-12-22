import DirectPair
/-! Ordinary two-link proposals have the required expected charge and crossing probabilities. -/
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
include t h hi ht

omit t h hi ht in
theorem pair_debit {a b c x y k : Rat} (hk : 0<k) (ha : 0≤a) (hb : k*b≤a)
    (hc : k*c≤a) (he : x≤b+y+c) : k*(x-y)≤32*a := by
  have hu := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hk)
  rw [Rat.mul_add,Rat.mul_add] at hu
  grind

omit t h hi ht in
theorem pair_usage {a b c x k : Rat} (hk : 0<k) (ha : 0≤a) (hb : k*b≤a)
    (hc : k*c≤a) (he : x≤b+c) : k*x≤32*a := by
  have hu := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hk)
  rw [Rat.mul_add] at hu
  grind

theorem direct_rule (hr : r ∈ H.ordList L a) (hz : H.CrossZero d M L a j S r σ)
    (u : H.BidLaw d M L a j r π m₁) (w : H.BidLaw d M L a j r π' m₂)
    (h1 : ∀ i, π i=true → H.Reaches d M L a j S r (fun o => !(σ o)) i)
    (h2 : ∀ i, π' i=true → H.Reaches d M L a j S r σ i) :
    H.PartialRule d M L a j S r σ [r] (m₁.combine m₂ (directPair r)) := by
  refine ⟨combine_valid u.valid w.valid _,?_,?_,?_⟩
  · intro m hm
    obtain ⟨x,hx,y,hy,rfl⟩ := combine_cases hm
    obtain ⟨ha,ha'⟩ := u.gives _ hx
    obtain ⟨hb,hb'⟩ := w.gives _ hy
    exact t.direct_proposal h hi ht hr hz ha hb (h1 _ ha') (h2 _ hb')
  · intro X _
    rw [rs_cons,rs_nil,Rat.add_zero]
    apply pair_usage (beta_pos j) (h.source_nonneg _ _) (u.crosses X) (w.crosses X)
    apply combine_event u.valid w.valid
    intro x _ y _
    simp [contactAt,tentative,directPair]
  rw [rs_cons,rs_nil,Rat.add_zero]
  apply pair_debit (beta_pos j) (t.prepared.region_j_nn h (ordinary_iff.mp hr).1) u.fee w.fee
  have hx : m₁.mean Bid.excess + rent r=m₁.mean (fun x => x.excess+rent r) := by
    rw [mean_add,u.valid.constant]
  rw [hx]
  exact combine_bound u.valid w.valid (fun _ _ _ _ => Rat.le_refl)

end Sampled
end ConstrainedForest.Instance.TrailSystem

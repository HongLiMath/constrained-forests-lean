import SpareTips
/-! On a short packing, all four residual gates are nonempty and the two residual gates on each side retain almost unit mass. -/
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

open GreedyPort
variable {x₁ x₂ y₂ z₁ z₂ : I.Vertex} {A' B' : I.Cut}

variable {D₀ : Gates I} {g g' : Fork I} {L₀ : List (Fork I)}

variable {D₁ : Gates I} {k₀ k₁ : Key I} {p₀ : Trail I} {y₃ : I.Vertex}

structure FullTips (r : Branch I.n) (B : Bool → I.Cut) : Prop where
  live : ∀ b, Live (B b)
  inside : ∀ b, sub (B b) H.P
  large : 1-11*betaAt j≤H.sourceCut d M r (cup (B true) (B false))

def remaining (r : Branch I.n) (o o' : Rise I.n) :=
  H.spareGate d M r (H.matchedGate d M L a j S r o o')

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

theorem spare_live (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hl : (H.shipments d M r D₀).total<betaAt j) (b : Bool) :
    Live (H.spare d M r D₀ (H.tip d M L a j S o b)) := by
  have hc := in_kept ho
  have hp := in_partner ho
  have ha := (t.pair_support h hi hj (retained_post hc) hp).above.narrower
    (t.tip_sub h hi (retained_post hc) b)
  have he := t.spare_cost h (in_ord ho) ha D₀
  rw [←t.portQuota_total (in_ord ho) (ha.narrower spare_sub)] at he
  have hu := (show ∀ a b c e : Rat, 0<b → 4096*b≤2*a → e<b → a≤c+4*e → 0<c by
    intros;grind) _ _ _ _ (beta_pos j) (t.tip_big h hi hj hc hp b) hl he
  obtain ⟨x,hx,_⟩ := rs_pos hu
  exact ⟨x,mem_verts.mp hx⟩

theorem spare_supply (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hl : (H.shipments d M r D₀).total<betaAt j) (c : Bool) :
    let B := fun b : Bool => H.spare d M r D₀ (H.tip d M L a j S o (if b then c else !c))
    H.FullTips d M j r B := by
  have hc := in_kept ho
  have hp := in_partner ho
  have hm := retained_post hc
  have ht := sub_cup (t.tip_sub h hi hm true) (t.tip_sub h hi hm false)
  have hs := (t.pair_support h hi hj hm hp).above.narrower ht
  have h1 := t.spare_cost h (in_ord ho) hs D₀
  have h2 := (show ∀ a b c e : Rat, e<b → 1-7*b≤a → a≤c+4*e → 1-11*b≤c by
    intros;grind) _ _ _ _ hl (t.tips_total h hi hj hc hp) h1
  rw [spare_cup] at h2
  refine ⟨fun b => t.spare_live h hi hj ho hl _,fun _ => sub_trans spare_sub (t.tip_inside h hi hm _),?_⟩
  cases c
  · rw [show (cup (H.spare d M r D₀ (H.tip d M L a j S o true))
        (H.spare d M r D₀ (H.tip d M L a j S o false)))=
        cup (H.spare d M r D₀ (H.tip d M L a j S o false))
        (H.spare d M r D₀ (H.tip d M L a j S o true)) by funext x; exact Bool.or_comm _ _] at h2
    exact h2
  exact h2

theorem spare_full (hj : j ∈ levels) (hs : H.ShortShip d M L a j S r o o') :
    let D := H.remaining d M L a j S r o o'
    H.FullTips d M j r D.left ∧ H.FullTips d M j r D.right :=
  ⟨t.spare_supply h hi hj (pair_members hs.1).1 hs.2 _,
   t.spare_supply h hi hj (pair_members hs.1).2 hs.2 _⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem

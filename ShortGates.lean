import GateDirection
/-! All data needed for the four-type painting follow from a short packing in the selected gates. -/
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

open FourWay
variable {a₀ : I.Cut} {Z₀ : Fin 2 → I.Cut}

structure FourReady (r : Branch I.n) (D : Gates I) (A : I.Cut) : Prop extends
    H.HasPorts D, GatePosition A D where
  child : A ∈ r.kids
  wideLeft : 1-11*betaAt j ≤ H.sourceCut d M r D.leftArea
  wideRight : 1-11*betaAt j ≤ H.sourceCut d M r D.rightArea
  impossible : ∀ g, g ∈ H.forks d r D → False

structure TypeColors (D : Gates I) (Z : Fin 2 → I.Cut) : Prop where
  left : ∀ b x, D.left b x=true → hue Z x=lColor b
  right : ∀ b x, D.right b x=true → hue Z x=rColor b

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
theorem spare_area (c : Bool) (o : Rise I.n) :
    sub (cup (H.spare d M r D₀ (H.tip d M L a j S o c))
      (H.spare d M r D₀ (H.tip d M L a j S o (!c)))) (H.tipPair d M L a j S o) := by
  unfold tipPair
  cases c
  · exact sub_cup (sub_trans spare_sub (inr_sub _ _)) (sub_trans spare_sub (inl_sub _ _))
  exact sub_cup (sub_trans spare_sub (inl_sub _ _)) (sub_trans spare_sub (inr_sub _ _))

theorem tip_pair_sub (ho : o ∈ H.posts d M L a j S) :
    sub (H.tipPair d M L a j S o) o.child :=
  sub_cup (t.tip_sub h hi ho true) (t.tip_sub h hi ho false)

theorem short_ready (hj : j ∈ levels) (hs : H.ShortShip d M L a j S r o o') :
    H.FourReady d M j r (H.remaining d M L a j S r o o') (gateChild r o.child) := by
  obtain ⟨ho,hd⟩ := pair_members hs.1
  obtain ⟨hl,hr⟩ := t.spare_full h hi hj hs
  obtain ⟨hu,hv,hw⟩ := t.gate_position h hi hj hs.1
  let D := H.matchedGate d M L a j S r o o'
  let σ := H.endsAt d M L a j S r o o'
  have h1 := sub_trans (spare_area (D₀:=D) (r:=r) (H:=H) (d:=d) (M:=M) (L:=L) (a:=a)
    (j:=j) (S:=S) (σ o) o) (t.tip_pair_sub h hi (retained_post (in_kept ho)))
  have h2 := sub_trans (spare_area (D₀:=D) (r:=r) (H:=H) (d:=d) (M:=M) (L:=L) (a:=a)
    (j:=j) (S:=S) (σ o') o') (t.tip_pair_sub h hi (retained_post (in_kept hd)))
  exact ⟨⟨fun b => ⟨hl.live b,hl.inside b⟩,fun b => ⟨hr.live b,hr.inside b⟩⟩,
    ⟨sub_trans h1 hv,fun x hx => hw _ (h2 x hx)⟩,hu,hl.large,hr.large,
    fun _ hg => spare_forbidden h _ hg⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem

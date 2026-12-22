import ForkRule
/-! All cases of the deterministic operation list. Only a short maximal packing needs the nonintersection cut test. -/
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

def matchedGate (r : Branch I.n) (o o' : Rise I.n) :=
  H.gate d M L a j S (H.endsAt d M L a j S r o o') o o'
def ShortShip (r : Branch I.n) (o o' : Rise I.n) :=
  H.inbox d M L a j S r=[o,o'] ∧
  (H.shipments d M r (H.matchedGate d M L a j S r o o')).total<betaAt j
def pickEnds (r : Branch I.n) : Rise I.n → Bool :=
  match H.inbox d M L a j S r with
  | [o,o'] => H.endsAt d M L a j S r o o'
  | _ => fun _ => true
def principalLaw (r : Branch I.n) :=
  match H.inbox d M L a j S r with
  | [o] => H.singleRule d M L a j S r o
  | [o,o'] =>
    let G := H.matchedGate d M L a j S r o o'
    if betaAt j≤(H.shipments d M r G).total then H.forkRule d M r G
    else H.doubleRule d M L a j S r o o'
  | _ => []
def teamLaw (r : Branch I.n) :=
  H.supplement d M L a j S r (H.pickEnds d M L a j S r) (H.principalLaw d M L a j S r)
    (H.inbox d M L a j S r)
def farMoves := H.farPlan d M L a j S (H.pickEnds d M L a j S) (H.teamLaw d M L a j S)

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
theorem short_pair (hs : H.ShortShip d M L a j S r o o') :
    H.inbox d M L a j S r=[o,o'] := hs.1

theorem proposal_valid (hj : j ∈ levels) (hf : H.TrailBound d)
    (hu : ∀ r o o', H.ShortShip d M L a j S r o o' →
      H.CrossZero d M L a j S r (H.endsAt d M L a j S r o o'))
    (hr : r ∈ H.principals d M L a j S) :
    H.PartialRule d M L a j S r (H.pickEnds d M L a j S r) [r] (H.principalLaw d M L a j S r) := by
  have hl := t.inbox_length h hi hj r
  obtain ⟨o,ho⟩ := principal_iff.mp hr
  unfold pickEnds principalLaw
  cases he : H.inbox d M L a j S r with
  | nil => rw [he] at ho; cases ho
  | cons a₁ xs =>
    cases xs with
    | nil => exact t.single_rule h hi ht hj hf he
    | cons a₂ ys =>
      cases ys with
      | nil =>
        simp only
        split
        next hk => exact t.fork_rule h hi ht hj he hk
        next hk => exact t.double_rule h hi ht hj hf he (hu _ _ _ ⟨he,Rat.not_le.mp hk⟩)
      | cons => simp [he] at hl

theorem far_chosen (hj : j ∈ levels) (hf : H.TrailBound d)
    (hu : ∀ r o o', H.ShortShip d M L a j S r o o' →
      H.CrossZero d M L a j S r (H.endsAt d M L a j S r o o'))
    (hg : H.baseGap d L a S C F ≤ uPower 35*W)
    (ha : let A := H.farMoves d M L a j S
          let g := A.fix (frequency j)
          Assessed H d C F (oldPart H d M L a S A g) (A.paid g)) :
    rs (H.farPosts d M L a j S) (H.stopPrice d M L a j S) ≤
      (51/100)*H.escapeCost d M L a j S+uPower 20*W :=
  t.far_estimate h hi (θ:=H.pickEnds d M L a j S) (Ω:=H.teamLaw d M L a j S) hj hf
    (fun _ hr => t.all_partners h hi hj hf (t.proposal_valid h hi ht hj hf hu hr)) hg ha
#print axioms far_chosen

end Sampled
end ConstrainedForest.Instance.TrailSystem

import DirectRule
/-! One request is served by a pair of endpoint draws, with no cross-block comparison. -/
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

def singleRule (r : Branch I.n) (o : Rise I.n) :=
  (H.endLaw d M L a j S o r false).combine (H.endLaw d M L a j S o r true) (directPair r)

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

theorem single_rule (hj : j ∈ levels) (hf : H.TrailBound d) (he : H.inbox d M L a j S r=[o]) :
    H.PartialRule d M L a j S r (fun _ => true) [r] (H.singleRule d M L a j S r o) := by
  have ho : o ∈ H.inbox d M L a j S r := by rw [he];exact List.mem_cons_self
  have h1 := t.port_offer h hi hj (in_kept ho) (in_partner ho) hf false
  have h2 := t.port_offer h hi hj (in_kept ho) (in_partner ho) hf true
  have hz : H.CrossZero d M L a j S r (fun _ => true) := by
    intro u hu v hv hn
    rw [he] at hu hv
    exact False.elim (hn ((List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm))
  apply t.direct_rule h hi ht (in_ord ho) hz h1 h2
  · intro i hi o' ho'
    rw [he] at ho'
    rw [List.mem_singleton.mp ho'];exact hi
  intro i hi o' ho'
  rw [he] at ho'
  rw [List.mem_singleton.mp ho'];exact hi
#print axioms single_rule

end Sampled
end ConstrainedForest.Instance.TrailSystem

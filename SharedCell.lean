import CentralPaint
/-! The local mass crossing two disjoint terminal subsets belongs to the shared capacity of their enclosing wings. -/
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

variable {J : List (Key I)} {Φ₀ : Key I → Trail I → Rat} {Φ : Key I → Pin I → Color 2}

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
include t h

omit t h in
theorem two_bits (hd : disj A B) (hu : sub U A) (hv : sub V B)
    (hh : (up U p != up U l)=true) (hi : (up V p != up V l)=true) :
    joins (up A) (up B) p l=true := by
  have h₁ := up_sub hu p
  have h₂ := up_sub hv p
  have h₃ := up_sub hu l
  have h₄ := up_sub hv l
  have h₅ := up_disj hd p
  have h₆ := up_disj hd l
  simp only [joins,Bool.or_eq_true,Bool.and_eq_true]
  grind

theorem cell_shared (hr : r ∈ H.ordList L a) (hd : disj A B) (hu : sub U A) (hv : sub V B) :
    H.cell d M r U V≤H.shared d M A B := by
  rw [cell,poolMass,pool,rs_filter,shared,←H.spend_eval,spend]
  apply Rat.le_trans (b:=rs (H.localList d M r)
    (fun e => e.rate H*ind (joins (up A) (up B) e.src e.dst)))
  · apply rs_mono
    intro e he
    rw [Rat.mul_comm]
    apply Rat.mul_le_mul_of_nonneg_left _ (h.placed.local_rate_nn h.ready _ _ he)
    apply ind_mono
    unfold bothCuts
    rw [t.bid_flag hr he,t.bid_flag hr he,Bool.and_eq_true]
    exact fun h => two_bits hd hu hv h.1 h.2
  rw [localList,rs_filter]
  apply rs_mono
  intro e he
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ind_le _)
    (Rat.mul_nonneg (rate_nn h.placed h.ready he) (ind_nonneg _)))
    (by rw [Rat.one_mul];exact Rat.le_refl)

end Sampled
end ConstrainedForest.Instance.TrailSystem

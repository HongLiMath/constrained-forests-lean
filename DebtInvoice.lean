import TotalFaults
/-! Total cost of the extra transitions on the principal paths and all foreign segments. -/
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

def greenDebt (r : Branch I.n) (D₀ : Gates I) (A : I.Cut) (k : Key I) (p : Trail I) :=
  if H.green d k p then H.typeDebt d r D₀ A k p else 0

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
theorem debt_at (A : I.Cut) (D₀ : Gates I) (r : Branch I.n) (k : Key I) :
    I.copySize*rs H.G (H.greenDebt d r D₀ A k) ≤
    6*(I.copySize*rs H.G (H.greenFee d D₀ k))+8*H.faultBill d r D₀ k (A k.2) := by
  have he : H.greenDebt d r D₀ A k = fun p =>
      6*H.greenFee d D₀ k p+8*rs (H.arrows d k (A k.2) p) (faults (H.readings d r D₀ k (A k.2))) := by
    funext p
    unfold greenDebt greenFee typeDebt arrows
    cases H.green d k p <;> simp
  rw [he,rs_add,rs_smul,rs_smul]
  exact (show ∀ x y z w : Rat, w*y≤z → w*(6*x+8*y)≤6*(w*x)+8*z by intros;grind)
    _ _ _ _ (arrow_faults A D₀ r k)

theorem full_tolls (hr : r ∈ H.ordList L a) (hl : H.lossMark d M L a r=false)
    (m : H.FourReady d M j r D₀ A) :
    rs (H.atSource d L a r) (fun k => I.copySize*rs H.G (H.greenDebt d r D₀ A k) +
      5*(I.copySize*changes (H.guests d k) (H.typePaint d r D₀ A k)))≤
      132*betaAt j+12*uPower 90+52000*uPower 30 := by
  have hd := t.total_faults h A hr hl m.toHasPorts
  have hm := t.missing_paid h hr m
  have hh := rs_mono (xs:=H.atSource d L a r) (fun k _ => price_add
    (debt_at (H:=H) (d:=d) A D₀ r k) (Rat.mul_le_mul_of_nonneg_left
      (guest_faults (H:=H) (d:=d) A D₀ r k) (by decide +kernel : (0:Rat)≤5)))
  apply Rat.le_trans hh
  rw [rs_add,rs_add,rs_smul _ 6,rs_smul _ 8,rs_smul _ 5]
  exact (show ∀ x y b u z : Rat, x≤22*b+2*u → y≤4000*z →
    6*x+8*y+5*y≤132*b+12*u+52000*z by intros;grind) _ _ _ _ _ hm hd

#print axioms full_tolls

end Sampled
end ConstrainedForest.Instance.TrailSystem

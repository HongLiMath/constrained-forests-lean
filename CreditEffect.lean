import PrincipalTest
/-! After the signed correction only the foreign pieces, inner hooks and charged interfaces remain. -/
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

def collar (k : Key I) := I.copySize*rs H.G (fun p => ind (H.green d k p)*χ)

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

theorem inner_hooks (hk : k₀ ∈ H.groups d) (f : Pin I → Color 2) :
    I.copySize*changes (H.hooks d false k₀) f ≤ H.collar d k₀ := by
  let B : Palette I (Color 2) := ⟨fun _ => none,f,fun _ => f,fun _ => true,fun _ _ => false⟩
  apply Rat.le_trans _ (forced_bound hk true)
  rw [← B.forced_eq (H:=H) (d:=d) (j:=k₀)]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt I.copy_pos)
  rw [Palette.forced,show B.force k₀=true by rfl,ind_true,Rat.one_mul,changes,hooks,rs_flat]
  apply rs_mono
  intro p _
  rw [rs_flat]
  apply rs_mono
  intro q _
  cases he : H.hooked d k₀ p q with
  | false => simp [hooksAt,he];exact Rat.le_refl
  | true =>
    simp only [hooksAt,he,if_true,Bool.false_eq_true,if_false,rs_cons,rs_nil,Rat.add_zero,ind_true]
    exact ink_le _ _

theorem credit_effect (hk : k₀ ∈ H.groups d) (R : Key I → Trail I → Rat)
    (Φ : Key I → Pin I → Color 2) :
    5*H.localPaint d Z₀ k₀ (Φ k₀) +
      I.copySize*rs H.G ((H.mixPaint d M Z₀ Φ).credit H d R k₀) ≤
    I.copySize*rs H.G (R k₀) + 5*(I.copySize*changes (H.guests d k₀) (Φ k₀)) +
      10*H.collar d k₀ := by
  have he : changes (H.belonging d k₀) (Φ k₀) =
      rs H.G (fun p => changes (H.greenAt d k₀ p) (Φ k₀)) := rs_flat _ _ _
  have hh : (fun p => (H.mixPaint d M Z₀ Φ).damageAt H d p k₀) =
      H.pathMiss d Z₀ k₀ (Φ k₀) := rfl
  unfold localPaint coreNetwork otherEdges Palette.credit
  rw [changes_add,changes_add,he,rs_sub,rs_smul,rs_add,hh]
  exact (show ∀ a b c d x y z f : Rat, a*c≤f → d≤f →
    5*(a*(b+(x+c))+d+a*y)+a*(z-5*(b+y))≤a*z+5*(a*x)+10*f by
    intros;grind) _ _ _ _ _ _ _ _ (inner_hooks hk _) (forced_bound hk _)

end Sampled
end ConstrainedForest.Instance.TrailSystem

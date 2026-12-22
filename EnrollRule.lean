import EnrollMove
/-! The bounds on the partial laws are preserved by independent draws at a new server. -/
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
include t h

omit t h in
theorem extra_bill {x y w z a b k : Rat} (hk : 0<k) (ha : 0≤a) (hx : k*x≤a)
    (hy : k*(y-w)≤32*b) (hz : z≤x+y) : k*(z-w)≤32*(a+b) := by
  have he := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt hk)
  rw [Rat.mul_add] at he
  grind

omit t h in
theorem extra_cross {x y z a b k : Rat} (hk : 0<k) (ha : 0≤a) (hx : k*x≤a)
    (hy : k*y≤32*b) (hz : z≤x+y) : k*z≤32*(a+b) := by
  have he := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt hk)
  rw [Rat.mul_add] at he
  grind

theorem enroll_rule (hd : Register (I:=I) v R Q) (hv : v ∈ H.ordList L a)
    (hm : H.PartialRule d M L a j S r σ R ν) (hb : H.BidLaw d M L a j v π m₁)
    (hx : ∀ b, m₁.Occurs b → ∀ q ∈ H.tasks d M L a j S r, H.claimSide d M L a j S r σ q b.edge.1=
      H.claimSide d M L a j S r σ q b.edge.2) :
    H.PartialRule d M L a j S r σ Q (m₁.combine ν (enroll v)) := by
  refine ⟨combine_valid hb.valid hm.valid _,?_,?_,?_⟩
  · intro m hu
    obtain ⟨b,hb',m',hm',rfl⟩ := combine_cases hu
    exact t.enroll_move h hd hv (hm.sound _ hm') (hb.gives _ hb').1 (hx b hb')
  · intro X hX
    rw [hd.sum]
    apply extra_cross (beta_pos j) (h.source_nonneg _ _) (hb.crosses X) (hm.traffic X hX)
    exact combine_event hb.valid hm.valid (fun _ _ _ _ he => extra_contact hd he)
  rw [hd.sum]
  apply extra_bill (beta_pos j) (t.prepared.region_j_nn h (ordinary_iff.mp hv).1) hb.fee hm.fee
  exact combine_bound hb.valid hm.valid (fun _ _ _ _ => Rat.le_refl)

end Sampled
end ConstrainedForest.Instance.TrailSystem

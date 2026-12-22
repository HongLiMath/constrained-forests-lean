import TwoWingsBill
/-! The upper and lower bounds on the tested physical coloring contradict one another if the union is required. -/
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
include t h hi

omit t h hi in
theorem fork_arithmetic {x y z u v b c e P L Q w : Rat}
    (hb : 0<b) (hu : 1000000000*u≤b) (hv : 1000000000*v≤b)
    (hc : c+e≤u) (he : 0≤e)
    (hx : x≤2+2*b+3*u) (hy : y≤2+2*b+3*u) (hz : 800*b≤z)
    (hp : P≤4*b) (hl : 5*L+Q≤132*b+12*u+52000*v+20*c)
    (hw : w=P+L) (ht : 4≤x+y-z+5*(x-2+(y-2)+w)+Q+e) : False := by
  grind

theorem fork_zero (hj : j ∈ levels) (hr : r ∈ H.ordList L a) (hl : H.lossMark d M L a r=false)
    (m : H.FourReady d M j r D₀ A) (hc : TypeColors D₀ Z₀) (hx : H.Marking d M Z₀)
    (ht : I.Tested s.y (H.forkRows d M L a r D₀ A Z₀))
    (h0 : I.f (Z₀ 0)=true) (h1 : I.f (Z₀ 1)=true)
    (hu : H.bar d M (Z₀ 0)≤2+2*betaAt j+3*uPower 90)
    (hv : H.bar d M (Z₀ 1)≤2+2*betaAt j+3*uPower 90)
    (hw : 800*betaAt j≤H.shared d M (Z₀ 0) (Z₀ 1))
    (he : H.restPaint d M L a r Z₀≤4*betaAt j) : I.f (cup (Z₀ 0) (Z₀ 1))=false := by
  apply Bool.eq_false_iff.mpr
  intro h2
  have hh := principal_check h hx (t.principal_fits h hr m hc) ht h0 h1 h2
  rw [hx.three_total,surplus_two] at hh
  have hb : 1000000000*uPower 30 ≤ betaAt j := by
    apply Rat.le_trans (up_gap (by decide : 1<30))
    rw [up_one]
    exact Rat.le_trans beta_unit (beta_lower hj)
  exact fork_arithmetic (beta_pos j) (sub_unit hj) hb
    (Rat.le_trans (t.prepared.source_input h hi).overhead slack_bounds.2.2.2.1)
    h.overhead_nn hu hv hw he (t.central_price h hr hl m Z₀) (t.paint_split h hr D₀ A Z₀) hh

end Sampled
end ConstrainedForest.Instance.TrailSystem

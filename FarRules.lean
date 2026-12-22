import FarWings
/-! Local exchange laws retain the auxiliary edges while ordinary representatives of the other servers are added. -/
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

def rent (r : Branch I.n) : Rat := (1005/1000)*r.p
def tentative (R : Book I.n) (m : Move I) := R.map m.main ++ m.extra
def contactAt (R : Book I.n) (X : I.Cut) (m : Move I) := (tentative R m).any (straddles X)
def ExtraOK (r : Branch I.n) (σ : Rise I.n → Bool) (G : Graph I.Vertex) : Prop :=
  let side := H.claimSide d M L a j S r σ
  ∀ q ∈ H.tasks d M L a j S r, ∃ e ∈ G, H.P e.1=true ∧ H.P e.2=true ∧
    straddles (side q) e=true ∧ ∀ v ∈ H.tasks d M L a j S r, straddles (side v) e=true →
      Stable G (mixCut (side q) (side v)) ∧ H.need (mixCut (side q) (side v))=false

structure PartialMove (r : Branch I.n) (σ : Rise I.n → Bool) (R : Book I.n) (m : Move I) : Prop where
  valid : ∀ v ∈ R, v.owns (some (m.main v).1) (some (m.main v).2)=true
  actual : Supported (verts H.K) m.roads
  realizes : ∀ X, Stable m.roads X → Stable (tentative R m) X
  nonneg : 0 ≤ m.debit
  budget : rs m.roads (actualFee d) ≤ rs R Branch.p + m.debit
  safe : ∀ q ∈ H.tasks d M L a j S r, Stable (R.map m.main) (H.claimSide d M L a j S r σ q)
  paired : H.ExtraOK d M L a j S r σ m.extra

structure PartialRule (r : Branch I.n) (σ : Rise I.n → Bool) (R : Book I.n) (ν : Law (Move I)) : Prop where
  valid : ν.Valid
  sound : ∀ m, ν.Occurs m → H.PartialMove d M L a j S r σ R m
  traffic : ∀ X, QuietChild r X →
    betaAt j*ν.event (contactAt R X) ≤ 32*rs R (fun v => H.sourceCut d M v X)
  fee : betaAt j*(ν.mean Move.debit-rent r) ≤ 32*rs R (H.sourceJ d M L a)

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
theorem paired_rule (he : H.ExtraOK d M L a j S r (θ r) m.extra)
    (hq : q ∈ H.tasks d M L a j S r) :
    Paired H (H.farPlan d M L a j S θ Ω) r m q := .inr (he q hq)

omit t h hi in
theorem exposure_eq (r : Branch I.n) (m : Move I) :
    (H.farPlan d M L a j S θ Ω).exposed r m=tentative (H.team d M L a j S r) m := rfl

omit t h hi in
theorem price_room (r : Branch I.n) (hr : 0≤r.p) : r.p ≤ rent r :=
  by
    have hs := Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (1:Rat)≤1005/1000) hr
    rwa [Rat.one_mul] at hs

omit t h hi in
theorem room_nn (r : Branch I.n) (hr : 0≤r.p) : 0≤rent r := Rat.le_trans hr (price_room r hr)

end Sampled
end ConstrainedForest.Instance.TrailSystem

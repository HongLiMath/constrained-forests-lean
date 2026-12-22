import MinimumFaults
/-! Four distance tests at each pin. Only changes against the specified direction require payment. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet Planar Strata FG Off Paint
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {L : Book I.n} {a : I.Cut → Bool} {r : Branch I.n} {k j : Key I} {b c : Bool}
    {p : Trail I} {q : Tile I} {i : LineSeg I} {v w : Pin I} {s : I.Site} {y : I.Point}
    {x z u f : I.Vertex} {A B X U V : I.Cut} {D D' : Gates I} {τ t θ : Rat} {l : Nat}

open FourWay
variable {C : Pin I → Types} {γ : Rat} {E : Lines I} {δ : Bool} {Z : Fin 2 → I.Cut}

def slackSize (r : Branch I.n) := (1/1000:Rat)*r.p
def highEnd (r : Branch I.n) := (1+gammaCF)*r.p
def reachLevels (H : I.TrailSystem) (d : Table I.n) (r : Branch I.n) (D : Gates I) (k : Key I)
    (b : Bool) : Levels (Pin I) where
  left := fun v c => depth (D.left c) (v.dist d) - H.sideDist d k b v
  right := fun v c => depth (D.right c) (v.dist d)+H.sideDist d k b v-highEnd r
def sweepAt (H : I.TrailSystem) (d : Table I.n) (r : Branch I.n) (D : Gates I) (k : Key I)
    (b : Bool) :=
  (H.reachLevels d r D k b).choose (H.network d k b) (slackSize r)
def readings (H : I.TrailSystem) (d : Table I.n) (r : Branch I.n) (D : Gates I) (k : Key I)
    (b : Bool) :=
  (H.reachLevels d r D k b).read (H.sweepAt d r D k b)
def faultBill (H : I.TrailSystem) (d : Table I.n) (r : Branch I.n) (D : Gates I) (k : Key I)
    (b : Bool) :=
  I.copySize*rs (H.network d k b) (faults (H.readings d r D k b))

structure HasPorts (H : I.TrailSystem) (D : Gates I) : Prop where
  left : ∀ b, Live (D.left b) ∧ sub (D.left b) H.P
  right : ∀ b, Live (D.right b) ∧ sub (D.right b) H.P

theorem slack_pos (hr : 0<r.p) : 0<slackSize r := Rat.mul_pos (by decide +kernel) hr

namespace HasPorts
variable (u₀ : H.HasPorts D)
include u₀
theorem inc_left (hi : H.Fair d i) (r : Branch I.n) (k : Key I) (b c : Bool) :
    (H.reachLevels d r D k b).left i.y c ≤
    (H.reachLevels d r D k b).left i.x c+arcLoss (H.sideDist d k b) i := by
  have hu := hi.lips (u₀.left c).2 (u₀.left c).1
  exact (show ∀ a x e f t : Rat, a≤e+x → a-t≤x-f+(e-t+f) by
    intro a x e f t hh
    rw [show x-f+(e-t+f)=e+x-t by grind,Rat.sub_eq_add_neg,Rat.sub_eq_add_neg]
    exact Rat.add_le_add_right.mpr hh)
    _ _ _ _ _ hu

theorem inc_right (hi : H.Fair d i) (r : Branch I.n) (k : Key I) (b c : Bool) :
    (H.reachLevels d r D k b).right i.x c ≤
    (H.reachLevels d r D k b).right i.y c+arcLoss (H.sideDist d k b) i := by
  have hu := hi.back.lips (u₀.right c).2 (u₀.right c).1
  dsimp only [Leg.back] at hu
  exact (show ∀ a x e f t z : Rat, a≤e+x → a+f-z≤x+t-z+(e-t+f) by
    intro a x e f t z hh
    rw [show x+t-z+(e-t+f)=e+x+f-z by grind,Rat.sub_eq_add_neg,Rat.sub_eq_add_neg]
    exact Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr hh))
    _ _ _ _ _ _ hu

variable (h : H.Placed d y) (hk : k ∈ H.groups d) (hr : 0<r.p)
include h hk hr
theorem sweep_spec (b : Bool) :
    0<H.sweepAt d r D k b ∧ H.sweepAt d r D k b<slackSize r ∧
    slackSize r*rs (H.network d k b) (faults (H.readings d r D k b)) ≤
      4*rs (H.network d k b) (arcLoss (H.sideDist d k b)) :=
  Levels.minimum _ (slack_pos hr) (fun _ he => h.loss_nn hk he)
    (fun _ he => u₀.inc_left (h.network_fair he) r k b)
    (fun _ he => u₀.inc_right (h.network_fair he) r k b)

theorem bill_bound (b : Bool) :
    r.p*H.faultBill d r D k b ≤ 4000*H.dirBill d k b := by
  have hh := (u₀.sweep_spec h hk hr b).2.2
  have he : 1000*slackSize r=r.p := by
    rw [slackSize,fraction_scale 1 1000 (by decide +kernel),Rat.one_mul]
  exact (show ∀ p x y z w : Rat, 0≤w → 1000*x=p → x*y≤4*z → p*(w*y)≤4000*(w*z) by
    intro p x y z w hw hp h
    have hx := Rat.mul_le_mul_of_nonneg_left h hw
    subst p
    grind) _ _ _ _ _ (Rat.le_of_lt I.copy_pos) he hh
end HasPorts
end ConstrainedForest.Instance.TrailSystem

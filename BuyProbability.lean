import NestedTargets
/-! Scale the prefix capacities into probabilities and allow one independent purchase at each ordinary child. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def buyScale := sigma0*2*(1/minBeta)
def buyCap := sigma0*(25/24)
def buyRate (e : Link I) := buyScale*e.rate H
def buyLaw := if sourceFlag L a o.parent.top then
    PrefixLaw.lottery (H.localList d M o.parent) H.buyRate
      (H.aimBit d M L a S o) (H.targets d M L a S o) buyCap
  else Law.pure []
def markedHit (us : List (Link I)) := decide (q ∈ H.targets d M L a S o) &&
    us.any (H.aimBit d M L a S o q)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

theorem sigma_pos : 0 < sigma0 := by decide +kernel
theorem buy_cap_pos : 0 ≤ buyCap := by decide +kernel
theorem buy_cap_lt : buyCap < 1 := by decide +kernel
theorem buy_scale_pos : 0 < buyScale :=
  Rat.mul_pos (Rat.mul_pos sigma_pos (by decide +kernel)) (inv_pos minBeta_pos)
theorem buy_scaled : buyScale*minBeta=sigma0*2 := by
  rw [buyScale,Rat.mul_assoc,inv_right minBeta_pos,Rat.mul_one]

theorem buy_enough {x v : Rat} (hx : x ≤ 25/24) (hv : minBeta*x ≤ 2*v) :
    sigma0*x ≤ least buyCap (buyScale*v) := by
  apply least_bound (Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt sigma_pos))
  apply Rat.le_of_mul_le_mul_left _ minBeta_pos
  rw [←Rat.mul_assoc,Rat.mul_comm minBeta,Rat.mul_assoc,
    ←Rat.mul_assoc minBeta,Rat.mul_comm minBeta buyScale,buy_scaled,Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt sigma_pos)

theorem Arena.buy_rates (h : H.Arena d M s) (r : Branch I.n) :
    Nonnegative (H.localList d M r) H.buyRate := fun _ he =>
  Rat.mul_nonneg (Rat.le_of_lt buy_scale_pos) (h.placed.local_rate_nn h.ready r _ he)

theorem Arena.buy_valid (h : H.Arena d M s) (L : Book I.n) (a : I.Cut → Bool)
    (S : Choice I) (o : Rise I.n) : (H.buyLaw d M L a S o).Valid := by
  unfold buyLaw
  split
  · exact PrefixLaw.valid (h.buy_rates _) buy_cap_pos buy_cap_lt
  exact valid_pure _

theorem Arena.buy_supported (h : H.Arena d M s) {us : List (Link I)}
    (he : (H.buyLaw d M L a S o).Occurs us) :
    us=[] ∨ ∃ e ∈ H.localList d M o.parent, us=[e] := by
  unfold buyLaw at he
  split at he
  · exact PrefixLaw.support (h.buy_rates _) buy_cap_pos he
  exact .inl ((occurs_pure _ _).mp he).symm

theorem marked_iff {us : List (Link I)} :
    H.markedHit d M L a q S o us=true ↔ q ∈ H.targets d M L a S o ∧
    ∃ e ∈ us, H.aimBit d M L a S o q e=true := by
  simp [markedHit]
end ConstrainedForest.Instance.TrailSystem

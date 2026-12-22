import RegisteredLoss
/-! Along an ascent there is at most one redirect. Its credit is therefore restored at most once. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def pathBill (m : BlendLaw I) := rs (ascent (H.sourceBook L a) q) fun o =>
  H.bothFees d M L a j q S o m
def pathLoss := rs (ascent (H.sourceBook L a) q) (H.fixedLoss d M L a j q S)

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

include hi hn in
theorem path_mean (hj : j ∈ levels) (hq : q ∈ H.ordList L a) :
    H.pathBill d M L a j q S (H.sourceLaw d M L a N) ≤ 1/1250 := by
  refine Rat.le_trans (rs_mono fun _ ho => t.phase_mean h hi hn hj hq ho) ?_
  rw [rs_add,rs_add,rs_smul,rs_smul,rs_mul]
  have hp := Rat.mul_le_mul_of_nonneg_left (t.redirect_once h hq j) postCap_nn
  have hu := Rat.mul_le_mul_of_nonneg_right (t.real_total h hq j) stepCap_nn
  rw [Rat.mul_one] at hp
  rw [Rat.one_mul] at hu
  exact Rat.le_trans (price_add (price_add
    (Rat.mul_le_mul_of_nonneg_left (t.attempt_total h hq j) (by decide +kernel)) hp) hu)
    (register_room j)

theorem path_paid (hq : q ∈ H.ordList L a)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) (j : Nat) :
    H.pathLoss d M L a j q S ≤ H.pathBill d M L a j q S m + H.restoreFee d M L a q S := by
  refine Rat.le_trans (rs_mono fun _ ho => t.phase_paid h hq ho he j) ?_
  rw [rs_add,rs_mul]
  have hy := Rat.mul_le_mul_of_nonneg_right (t.redirect_once h hq j) (restore_nn H d M L a q S)
  rw [Rat.one_mul] at hy
  exact Rat.add_le_add_left.mpr hy

theorem path_nn (j : Nat) (q : Branch I.n) :
    0 ≤ H.pathLoss d M L a j q S := rs_nonneg fun _ ho => t.fixed_nn h j ho

omit t h in
theorem stop_partition (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (j : Nat) (q : Branch I.n) (S : Choice I) :
    rs (ascent (H.sourceBook L a) q) (fun o => ind (H.redirect d M L a j q S o)) =
    rs (ascent (H.sourceBook L a) q) (fun o => ind (H.successful d M L a j q S o)) +
    rs (ascent (H.sourceBook L a) q) (fun o => ind (H.dropped d M L a j q S o)) := by
  rw [←rs_add]
  apply rs_congr
  intro o _
  unfold successful dropped
  cases H.redirect d M L a j q S o <;> cases H.usableStop d M L a j q S o <;> decide +kernel

theorem path_balance (hq : q ∈ H.ordList L a) (j : Nat) :
    let R := ascent (H.sourceBook L a) q
    1 ≤ rs R (H.binaryWeight d M L a j q S) + rs R (H.regionWeight d M L a j q S) +
      H.pathLoss d M L a j q S + rs R (fun o => ind (H.successful d M L a j q S o)) +
      ind (H.atRoot d M L a j q S) := by
  have hh := t.classification h hq j
  dsimp only at hh ⊢
  rw [stop_partition] at hh
  unfold pathLoss fixedLoss
  rw [rs_add,rs_add]
  exact (show ∀ x a b c e f : Rat, 1≤x+a+(b+c)+e+f → 1≤x+(e+c+a)+b+f by
    intros;grind) _ _ _ _ _ _ hh

end Sampled
end ConstrainedForest.Instance.TrailSystem

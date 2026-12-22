import PhaseFees
/-! The total unsigned loss is covered by the realized charges plus credit restored only for deletable edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def usableStop := H.twin d M L a S o.child q &&
  if H.exceptionAt d M L a j o then H.cleanKids d M L a S o.parent else H.attachedOK d M L a j S o
def dropped := H.redirect d M L a j q S o && !H.usableStop d M L a j q S o
def successful := H.redirect d M L a j q S o && H.usableStop d M L a j q S o
def fixedLoss := ind (H.veer d M L a j q S o) + ind (H.dropped d M L a j q S o) +
  H.invalidWeight d M L a j q S o
def restoreFee := (1/unitCF)*H.freeFlag d M L a q S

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
include t

omit t in
theorem restore_nn (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (S : Choice I) :
    0 ≤ H.restoreFee d M L a q S :=
  Rat.mul_nonneg (Rat.le_of_lt unit_inv) (ind_nonneg _)

theorem route_paid (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) (j : Nat) :
    ind (H.dropped d M L a j q S o) ≤ H.routeFee d M L a j q S o m +
      ind (H.redirect d M L a j q S o)*H.restoreFee d M L a q S := by
  unfold dropped routeFee usableStop
  cases hd : H.redirect d M L a j q S o with
  | false => simp;exact Rat.le_refl
  | true =>
    simp only [Bool.true_and,ind_true,Rat.one_mul,if_true]
    cases ht : H.twin d M L a S o.child q with
    | false => exact t.credit_paid hq ho ht he
    | true =>
      have hp := redirect_post hq ho hd ht
      refine Rat.le_trans ?_ ((show ∀ x y : Rat, 0≤y → x≤x+y by intros;grind)
        _ _ (restore_nn H d M L a q S))
      cases hc : H.exceptionAt d M L a j o with
      | true => exact t.kid_paid (ascent_iff.mp ho).1 he
      | false => exact t.attach_paid hp hc he

include h
theorem record_loss (ho : o ∈ ascent (H.sourceBook L a) q)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) (j : Nat) :
    H.invalidWeight d M L a j q S o ≤ H.phaseFee d M L a j q S o true m := by
  have hp := Rat.mul_le_mul_of_nonneg_left (t.record_paid (List.mem_filter.mp ho).1 he)
    (t.real_nn h j ho)
  change _ ≤ H.realWeight d M L a j q S o * H.recordFee d M L a S o.parent m
  unfold invalidWeight
  cases hc : H.recordOK d M L a S o <;> simpa [hc] using hp

theorem phase_paid (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) (j : Nat) :
    H.fixedLoss d M L a j q S o ≤ H.bothFees d M L a j q S o m +
      ind (H.redirect d M L a j q S o)*H.restoreFee d M L a q S := by
  exact (show ∀ a b c x y z v : Rat, a ≤ x → b ≤ y+v → c ≤ z →
      a+b+c ≤ x+y+z+v by intros; grind) _ _ _ _ _ _ _
    (t.deviation_paid h hq ho he j) (t.route_paid hq ho he j) (t.record_loss h ho he j)

theorem fixed_nn (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    0 ≤ H.fixedLoss d M L a j q S o :=
  Rat.add_nonneg (Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)) (t.invalid_nn h j ho)

end Sampled
end ConstrainedForest.Instance.TrailSystem

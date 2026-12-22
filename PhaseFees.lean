import AttachFee
/-! The charges registered just before and just after fixing a source. Only records are charged in the second phase. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def routeFee : BlendLaw I → Rat :=
  if H.redirect d M L a j q S o then
    if H.twin d M L a S o.child q then
      if H.exceptionAt d M L a j o then H.kidFee d M L a S o.parent
      else H.attachFee d M L a j S o
    else H.zeroFee d M L a q S o
  else fun _ => 0

def phaseFee (after : Bool) (m : BlendLaw I) :=
  if after then H.realWeight d M L a j q S o * H.recordFee d M L a S o.parent m
  else H.devFee d M L a j q S o m + H.routeFee d M L a j q S o m
def bothFees (m : BlendLaw I) :=
  H.phaseFee d M L a j q S o false m + H.phaseFee d M L a j q S o true m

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

theorem route_affine (j : Nat) (q : Branch I.n) (o : Rise I.n) :
    AffineOn (H.sourceBook L a) (H.routeFee d M L a j q S o) := by
  unfold routeFee
  split
  · split
    · split
      · exact t.kid_affine _
      · exact t.attach_affine _ _
    · exact t.credit_affine _ _
  · exact AffineOn.const _ _

theorem phase_affine (j : Nat) (q : Branch I.n) (o : Rise I.n) (b : Bool) :
    AffineOn (H.sourceBook L a) (H.phaseFee d M L a j q S o b) := by
  cases b
  · exact (deviation_affine _ _ _ _ _ _ _ _ _).add (t.route_affine _ _ _)
  · exact (t.record_affine _).scale _

omit t in
theorem redirect_post (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hd : H.redirect d M L a j q S o=true) (ht : H.twin d M L a S o.child q=true) :
    o ∈ H.posts d M L a j S :=
  post_iff.mpr ⟨(List.mem_filter.mp ho).1,_,stops_iff.mpr ⟨hq,(ascent_iff.mp ho).2.2,hd,ht⟩⟩

include h hi hn
theorem route_mean (hj : j ∈ levels) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.routeFee d M L a j q S o (H.sourceLaw d M L a N) ≤
    postCap*ind (H.redirect d M L a j q S o) := by
  unfold routeFee
  cases hd : H.redirect d M L a j q S o with
  | false => rw [ind_false,Rat.mul_zero];exact Rat.le_refl
  | true =>
    rw [ind_true,Rat.mul_one,if_pos rfl]
    split
    next ht =>
      have hp := redirect_post hq ho hd ht
      split
      · exact t.kid_mean h hi hn (post_ord hp)
      next hc => exact t.attach_mean h hi hn hp (Bool.eq_false_iff.mpr hc)
    next => exact Rat.le_trans (t.credit_mean h hi hn hj hq ho hd) postCap_nn

theorem phase_mean (hj : j ∈ levels) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.bothFees d M L a j q S o (H.sourceLaw d M L a N) ≤
      2*H.attemptAt d M L a j q S o + postCap*ind (H.redirect d M L a j q S o) +
        H.realWeight d M L a j q S o*stepCap :=
  price_add (price_add (t.deviation_mean h hi hn ho _) (t.route_mean h hi hn hj hq ho))
    (Rat.mul_le_mul_of_nonneg_left (t.record_mean h hi hn (ascent_iff.mp ho).1)
      (t.real_nn h j ho))

end Sampled
end ConstrainedForest.Instance.TrailSystem

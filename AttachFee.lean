import KeptPosts
/-! Three observable events pay for failure of the two prescribed end attachments. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def attachFee (m : BlendLaw I) :=
  (m (H.lead d M L a j o)).event (fun xs => !hasEntry xs o.child) +
  visit (H.competitors d M L a j o) o.child m +
  visit (H.seniors L a o.child) (H.center d M L a j S o) m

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
theorem competitors_in : InSet (H.sourceBook L a) (H.competitors d M L a j o) :=
  fun _ hr => senior_in _ (competitor_iff.mp hr).1

theorem attach_affine (j : Nat) (o : Rise I.n) :
    AffineOn (H.sourceBook L a) (H.attachFee d M L a j S o) :=
  ((AffineOn.one _ _ _).add (visit_affine _ (show (H.competitors d M L a j o).Nodup from
    ((t.senior_simple _).filter _).filter _) _)).add (visit_affine _ (t.senior_simple _) _)

omit t in
theorem attach_indicator (a b c : Bool) :
    ind (!(a && !b && c)) ≤ ind (!a)+ind b+ind (!c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem attach_paid (ho : o ∈ H.posts d M L a j S) (hc : H.exceptionAt d M L a j o=false)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    ind (!H.attachedOK d M L a j S o) ≤ H.attachFee d M L a j S o m := by
  rw [attachFee,he _ (ordinary_iff.mp (regular_lead hc)).1,event,mean_pure,
    visit_draw (S:=S) (fun _ hr => he _ (competitors_in _ hr))]
  exact Rat.le_trans (attach_indicator _ _ _) (Rat.add_le_add_left.mpr
    (clean_paid t (post_bright ho).block (Corridor.mid_sub _ _ _ _ _ _ _ _) he))

omit t in
theorem attach_budget (j : Nat) :
    (1+sourceSlack)*(tauAt j+2*uPower 90)+(1+sourceSlack)*(tauAt j+2*uPower 90)+
    laneCap ≤ postCap := by
  have hm := Rat.mul_le_mul_of_nonneg_right slack_twice
    (Rat.add_nonneg (Rat.le_of_lt (tau_pos j)) (Rat.mul_nonneg
      (show (0:Rat)≤2 by decide +kernel) (up_nn 90)))
  exact (show ∀ x b u l p : Rat, x ≤ 2*(4*b+2*u) → 40000*(4096*b) ≤ 1 →
    1000000000*u ≤ 1 → 50000*l=1 → 20000*p=1 → x+x+l ≤ p by
    intros;grind) _ _ _ _ _ hm (eta_cap j) (up_tiny (by decide)) (by decide +kernel)
      (by decide +kernel)

include h hi hn in
theorem attach_mean (ho : o ∈ H.posts d M L a j S) (hc : H.exceptionAt d M L a j o=false) :
    H.attachFee d M L a j S o (H.sourceLaw d M L a N) ≤ postCap := by
  refine Rat.le_trans (price_add (price_add (t.lead_mean h hi hn hc) ?_) ?_) (attach_budget j)
  · exact Rat.le_trans (t.visit_bound h hi hn competitors_in _)
      (Rat.mul_le_mul_of_nonneg_left (t.residual_hits h hi ho (regular_iff.mp hc).1) slack_factor)
  · exact Rat.le_trans (t.lane_mean h hi hn ((post_bright ho).line t h) (Rat.le_of_lt (beta_pos j)))
      (laneCap_bound (Rat.le_of_lt (beta_pos j)) (beta_trace j))

end Sampled
end ConstrainedForest.Instance.TrailSystem

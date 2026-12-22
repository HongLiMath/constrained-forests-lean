import SmallSide
/-! A pre-registered small-side event pays the price of a deviation and its mean is at most twice the attempt. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def devFee : BlendLaw I → Rat :=
  if sourceFlag L a o.parent.top && decide (H.augTrace d M L a S q o.child < betaAt j)
    && decide (H.minPort d M o (H.splitLabel d M L a S q) < etaAt j) then
      fun m => (m o.parent).event fun xs => hasEntry xs (H.bargain d M L a q S o)
  else fun _ => 0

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
theorem deviation_affine (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (j : Nat) (q : Branch I.n) (S : Choice I) (o : Rise I.n) :
    AffineOn (H.sourceBook L a) (H.devFee d M L a j q S o) := by
  unfold devFee
  split
  · exact AffineOn.one _ _ _
  · exact AffineOn.const _ _

include h
theorem deviation_paid (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) (j : Nat) :
    ind (H.veer d M L a j q S o) ≤ H.devFee d M L a j q S o m := by
  unfold devFee
  split
  · dsimp only
    rw [he _ (ascent_iff.mp ho).1,event,mean_pure]
    exact ind_mono (t.veer_hits h hq ho)
  · rename_i hn
    cases hv : H.veer d M L a j q S o with
    | false => exact Rat.le_refl
    | true =>
      obtain ⟨hl,hs⟩ := veer_iff.mp hv
      obtain ⟨hb,ht,_⟩ := largeAt_iff.mp hl
      exact False.elim (hn (by simp [hb,ht,hs]))

include hi hn in
theorem deviation_mean (ho : o ∈ ascent (H.sourceBook L a) q) (j : Nat) :
    H.devFee d M L a j q S o (H.sourceLaw d M L a N) ≤ 2*H.attemptAt d M L a j q S o := by
  simp only [devFee,attemptAt]
  split
  · have hl := t.hit_cut h hi hn (ascent_iff.mp ho).1 (H.bargain d M L a q S o)
    have hp : H.sourceCut d M o.parent (H.bargain d M L a q S o) =
        H.minPort d M o (H.splitLabel d M L a S q) := light_port _ _ _ _ _
    rw [hp] at hl
    exact Rat.le_trans hl (Rat.mul_le_mul_of_nonneg_right slack_twice (h.min_nn _ _))
  · rw [Rat.mul_zero];exact Rat.le_refl

omit t h in
theorem deviation_eq (he : m o.parent=m' o.parent) (H : I.TrailSystem) (d : Table I.n)
    (M : Engine I) (L : Book I.n) (a : I.Cut → Bool) (j : Nat) (q : Branch I.n) (S : Choice I) :
    H.devFee d M L a j q S o m=H.devFee d M L a j q S o m' := by
  unfold devFee
  split
  · dsimp only
    rw [he]
  · rfl

end Sampled
end ConstrainedForest.Instance.TrailSystem

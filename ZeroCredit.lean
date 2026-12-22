import WingAvoidance
/-! A single signed charge suffices at every level. Success certifies a simultaneously deletable edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def zeroWing := wing o.child (H.splitLabel d M L a S q)
  (I.f (wing o.child (H.splitLabel d M L a S q) false))
def zeroFee (m : BlendLaw I) := 1-(1/unitCF)*bypass (H.seniors L a o.child)
  (H.zeroWing d M L a q S o) m
def freeFlag := ind (!H.need (H.splitLabel d M L a S q))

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
theorem inactive_zero (hh : H.twin d M L a S o.child q=false) :
    I.f (H.zeroWing d M L a q S o)=false := by
  unfold twin at hh
  unfold zeroWing
  cases he : I.f (wing o.child (H.splitLabel d M L a S q) false) with
  | false => exact he
  | true => simpa [he] using hh

theorem credit_affine (q : Branch I.n) (o : Rise I.n) :
    AffineOn (H.sourceBook L a) (H.zeroFee d M L a q S o) :=
  (AffineOn.const _ _).sub ((AffineOn.limited _ (t.senior_simple _) _).scale _)

include h hi hn in
theorem credit_mean (hj : j ∈ levels) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hd : H.redirect d M L a j q S o=true) :
    H.zeroFee d M L a q S o (H.sourceLaw d M L a N) ≤ 0 := by
  have hm : unitCF ≤ bypass (H.seniors L a o.child) (H.zeroWing d M L a q S o)
      (H.sourceLaw d M L a N) := t.wing_avoidance h hi hn hj hq ho hd _
  have he := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt unit_inv)
  rw [inv_right unitCF_pos] at he
  exact (show ∀ x : Rat, 1≤x → 1-x≤0 by intros;grind) _ he

theorem credit_paid (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hh : H.twin d M L a S o.child q=false) (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    1 ≤ H.zeroFee d M L a q S o m+(1/unitCF)*H.freeFlag d M L a q S := by
  let U := H.zeroWing d M L a q S o
  have ha : IsBlock H.P (H.sourceBook L a) o.child := Layout.child_block (List.mem_filter.mp ho).1
  have hw : bypass (H.seniors L a o.child) U m ≤ H.freeFlag d M L a q S := by
    rw [bypass,fixed_miss (s:=S) (fun _ hr => he _ (senior_in _ hr))]
    apply ind_mono
    intro hx
    have hn : contact S (H.seniors L a o.child) U=false := (Bool.not_eq_true' _).mp hx
    have ht := t.no_contact ha (show sub U o.child from wing_sub _ _ _) hn
    exact (Bool.not_eq_true' _).mpr (free_iff.mp (t.free_side hq (ascent_iff.mp ho).2.2
      (t.joined.subset_block ha) (inactive_zero hh) ht)).2
  exact (show ∀ x y : Rat, x≤y → 1≤1-x+y by intros;grind) _ _
    (Rat.mul_le_mul_of_nonneg_left hw (Rat.le_of_lt unit_inv))

end Sampled
end ConstrainedForest.Instance.TrailSystem

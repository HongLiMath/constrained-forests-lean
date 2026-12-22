import LowEdges
/-! Pointwise accounting uses the meter only where there is an actual increment. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def realWeight := if H.largeAt d M L a j q S o then 0 else H.progressAt d M L a j q S o
def binaryWeight := if sourceFlag L a o.parent.top && H.cleanAt d M L a S o.parent.top then
  H.realWeight d M L a j q S o else 0
def regionWeight := if !sourceFlag L a o.parent.top && H.sparseAt d M L a S o.parent.top then
  H.realWeight d M L a j q S o else 0
def invalidWeight := if H.recordOK d M L a S o then 0 else H.realWeight d M L a j q S o

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem real_nn (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    0 ≤ H.realWeight d M L a j q S o := by
  unfold realWeight
  split
  · exact Rat.le_refl
  · exact t.progress_nn h _ ho

theorem real_le (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.realWeight d M L a j q S o ≤ H.progressAt d M L a j q S o := by
  unfold realWeight
  split
  · exact t.progress_nn h _ ho
  · exact Rat.le_refl

theorem real_total (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (H.realWeight d M L a j q S) ≤ 1 :=
  Rat.le_trans (rs_mono fun _ ho => t.real_le h _ ho) (t.progress_max h hq j)

theorem meter_partition (hq : q ∈ H.ordList L a) (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.progressAt d M L a j q S o ≤ H.realWeight d M L a j q S o +
      ind (H.redirect d M L a j q S o)+ind (H.veer d M L a j q S o) := by
  unfold realWeight
  split
  · rename_i hl
    have hm := t.progress_one h hq j ho
    rcases jump_partition hl with hr|hr
    · rw [hr,ind_true,Rat.zero_add]
      exact (show ∀ a b : Rat, a ≤ 1 → 0 ≤ b → a ≤ 1+b by intros;grind) _ _ hm (ind_nonneg _)
    rw [hr,ind_true,Rat.zero_add]
    exact (show ∀ a b : Rat, a ≤ 1 → 0 ≤ b → a ≤ b+1 by intros;grind) _ _ hm (ind_nonneg _)
  · exact (show ∀ a b c : Rat, 0 ≤ b → 0 ≤ c → a ≤ a+b+c by intros;grind)
      _ _ _ (ind_nonneg _) (ind_nonneg _)

omit t h in
theorem split_record (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (j : Nat) (q : Branch I.n) (S : Choice I) (o : Rise I.n) :
    H.realWeight d M L a j q S o =
      H.binaryWeight d M L a j q S o + H.regionWeight d M L a j q S o + H.invalidWeight d M L a j q S o := by
  unfold binaryWeight regionWeight invalidWeight recordOK
  cases sourceFlag L a o.parent.top <;> cases H.cleanAt d M L a S o.parent.top <;>
    cases H.sparseAt d M L a S o.parent.top <;> simp

theorem real_pos (ho : o ∈ ascent (H.sourceBook L a) q)
    (hp : 0 < H.realWeight d M L a j q S o) :
    H.augTrace d M L a S q o.child < betaAt j ∧ H.largeAt d M L a j q S o=false := by
  unfold realWeight at hp
  split at hp
  · exact False.elim (Rat.not_lt.mpr Rat.le_refl hp)
  rename_i hn
  refine ⟨Rat.not_le.mp fun hh => ?_,Bool.eq_false_iff.mpr hn⟩
  rw [progressAt,meter_after (t.asc_mono h ho) hh] at hp
  exact Rat.not_lt.mpr Rat.le_refl hp

end Sampled
end ConstrainedForest.Instance.TrailSystem

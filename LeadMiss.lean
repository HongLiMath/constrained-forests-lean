import OtherVisitors
/-! The probability that an ordinary representative misses a target is bounded by the complementary capacity. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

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
include t h hi hn

theorem one_outcome (hr : r ∈ H.ordList L a) {z : ConstrainedForest.Outcome (List (Link I))}
    (hz : z ∈ H.sourceLaw d M L a N r) : ∃ e, z.val=[e] := by
  obtain ⟨hm,hv⟩ := ordinary_iff.mp hr
  let R : Choice I := fun q => if q=r then z.val else S q
  have hs : H.Sampled d M L a W R := by
    refine ⟨t.prepared,?_⟩
    intro q hq
    unfold R
    split
    next he =>
      subst q
      exact (t.prepared.source_packed h hi hn hm).trees _ hz
    next => exact t.chosen _ hq
  simpa only [R,if_true] using hs.one hm hv

omit t h hi hn in
theorem missed_capacity (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (r : Branch I.n) (A : I.Cut) :
    rs (H.localList d M r) (fun e => e.rate H * ind (!e.across A)) =
      H.nodeMass d M r - H.sourceCut d M r A := by
  rw [sourceCut_sum]
  change _ = Strata.load (H.market d M) r - _
  rw [←H.local_load,←rs_sub]
  apply rs_congr
  intro e _
  cases e.across A <;> simp <;> grind

theorem miss_capacity (hr : r ∈ H.ordList L a) (A : I.Cut) :
    (H.sourceLaw d M L a N r).event (fun xs => !hasEntry xs A) ≤
    (1+sourceSlack)*(H.nodeMass d M r-H.sourceCut d M r A) := by
  have hv := (ordinary_iff.mp hr).1
  have hx := (t.prepared.source_capacity h hi hn hv).event_bound (fun e => !e.across A)
  simp only [Rat.mul_assoc,rs_smul] at hx
  rw [←missed_capacity]
  refine Rat.le_trans ?_ hx
  apply (t.slot_valid h hi hn hv).mono
  intro z hz
  obtain ⟨e,he⟩ := t.one_outcome h hi hn hr hz
  rw [he]
  simp [hasEntry];exact Rat.le_refl

theorem lead_mean (hc : H.exceptionAt d M L a j o=false) :
    (H.sourceLaw d M L a N (H.lead d M L a j o)).event (fun xs => !hasEntry xs o.child) ≤
      (1+sourceSlack)*(tauAt j+2*uPower 90) := by
  have hr := regular_lead hc
  exact Rat.le_trans (t.miss_capacity h hi hn hr _) (Rat.mul_le_mul_of_nonneg_left
    ((show ∀ x y u b : Rat, x≤1+u → 1-b≤y → 0≤u → x-y≤b+2*u by intros;grind)
      _ _ _ _ (t.rep_mass h hr).2 (heavy_iff.mp (main_source (regular_iff.mp hc).1)).2.2
      (up_nn _)) slack_factor)

end Sampled
end ConstrainedForest.Instance.TrailSystem

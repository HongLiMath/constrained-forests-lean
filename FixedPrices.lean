import SelectionBudget
/-! The comparison price is close to W. In particular the preparation cost and the sample surplus together meet the 100 mu bound. -/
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
include t h hi

omit t in
theorem comparison_gap : gap W F ≤ μ*W := by
  have he : 0 ≤ H.initError d M :=
    rs_nonneg fun _ hq => h.placed.node_cost_nn h.ready h.placed.coarse hq
  have hz : ConstrainedForest.tolerance ≤ μ :=
    hp_anti (by decide : 64 ≤ 300*R₀)
  have hh := (h.trial_start hi).1.total
  exact (show ∀ x y z c g a b : Rat, 0 ≤ x → 0 ≤ y → 0 ≤ c → 0 ≤ z →
    x+y+c+g+z ≤ a → a ≤ b → g ≤ b by intros;grind) _ _ _ _ _ _ _
    he (h.placed.extra_bound h.ready).1 hi.pre (gap_nonneg _ _) hh
    (Rat.mul_le_mul_of_nonneg_right hz (Rat.le_of_lt hi.positive))

theorem extra_small (hg : H.baseGap d L a S C F ≤ uPower 35*W) :
    H.treeExtra d L a S+C ≤ 100*μ*W := by
  have hh := (t.prepared.two_prices h hi).2.1
  have hp : uPower 35 ≤ μ := hp_anti (by decide : 64 ≤ 2200*35)
  have hw := Rat.le_of_lt hi.positive
  unfold baseGap at hg
  rw [t.ticket_identity] at hg
  have ht := comparison_gap h hi
  rw [gap_le] at hh ht
  exact (show ∀ w z m f c t b : Rat, w-z≤62*m*w → f-w≤m*w → c+(z+t)-f≤b →
      b≤m*w → 0≤m*w → t+c≤100*m*w by intros;grind)
    _ _ _ _ _ _ _ hh.2 ht.2 hg (Rat.mul_le_mul_of_nonneg_right hp hw)
      (Rat.mul_nonneg (Rat.le_of_lt mu_spec.1) hw)

theorem loss_estimate (hn : ConvexRecovery N) (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.twinZeros d M L a S))
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r))
    (hs : treePriority*H.sampleBill d L a S +
      (H.fees d M L a S m-H.fees d M L a S (H.sourceLaw d M L a N)) ≤
      H.startPrice d L a (H.sourceLaw d M L a N)) :
    H.baseGap d L a S C F ≤ uPower 35*W ∧ H.losses d M L a S ≤ 64*((1/1000)*H.Wzero L a) := by
  have hu := t.free_total h.placed.nonneg hf hc
  have hx := Rat.le_trans (rs_nonneg (fun _ hr => Rat.le_of_lt
    (t.ord_pos (free_iff.mp hr).1))) hu
  exact priority_budget (Rat.le_of_lt hi.positive) (t.prepared.two_prices h hi).2.1 hx
    (t.losses_nn h) (potential_shift hs (t.prepared.source_mean h hi hn)
      (t.fees_mean h hi hn)) (t.losses_paid h he) hu

end Sampled
end ConstrainedForest.Instance.TrailSystem

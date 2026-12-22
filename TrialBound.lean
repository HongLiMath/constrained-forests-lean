import ChargedSource
/-! The price-of-deletions inequality and undoing a full participant at most once per trial. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def rejected (a : I.Cut → Bool) (D : Branch I.n → Book I.n)
    (m : Branch I.n → Law (Draw I)) (p : Rat) :=
  rs L (excluded (H.trialBook L a D) m p a D)

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

variable {p K : Rat}
namespace TrialPlan
variable (t : H.TrialPlan d M L a z D)
include t

theorem undo (o : H.Offers d M (H.trialBook L a D) m)
    (hp : 0 < p) (hk : 0 ≤ K) (hb : ∀ q ∈ L, a q.top = true → q.k ≤ K) :
    p*H.rejected L a D m p ≤ K*earned (H.trialBook L a D) m := by
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (t.pay_total o) hk)
  rw [t.pass.sum,rejected,← rs_smul,← rs_smul]
  exact rs_mono fun q hq => t.pay_one o hp hk hq (hb q hq)

theorem trial_bound (h : H.Arena d M s) (hi : H.TrialInput d M s L W C F z)
    (hz : 0 ≤ z) (hw : 2*z ≤ w) (hw' : w ≤ 1)
    (hr : H.Rates d M (H.trialBook L a D) (later L a D) z w m)
    (hf : F ≤ C+rs (H.discounted d (H.trialBook L a D) m) (Link.length H d))
    (hp : 0 < p) (hk : 0 ≤ K) (hb : ∀ q ∈ L, a q.top = true → q.k ≤ K) :
    p*H.rejected L a D m p ≤ K*(11*z*W) :=
  Rat.le_trans (t.undo hr.offers hp hk hb) (Rat.mul_le_mul_of_nonneg_left
    (t.earned_upper h.placed h.ready hz hw hr hi hw' hf) hk)
end TrialPlan
end ConstrainedForest.Instance.TrailSystem

#print axioms ConstrainedForest.Instance.TrailSystem.TrialPlan.trial_bound

import LocalRates
/-! Realized sticker costs fit the regional or the active envelope as appropriate. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

namespace TrialPlan
variable (t : H.TrialPlan d M L a z D) (h : H.Placed d y) (hm : H.Ready M)
    (hz : 0 ≤ z) (hw : 2*z ≤ w) (hr : H.Rates d M (H.trialBook L a D) (later L a D) z w m)
include t h hm hz hw hr

theorem envelope_bound (hq : q ∈ H.trialBook L a D) :
    (m q).mean (H.sticker d) ≤ H.envelope d M (later L a D) q z w := by
  have ht := hr q hq
  have hp := t.trial_nn h hm hq
  rw [atRate] at ht
  rw [envelope,trialBase]
  cases ha : later L a D q.top with
  | true =>
    rw [if_pos ha] at ht
    rw [trialBase,if_pos ha] at hp
    apply Rat.le_trans (t.active_ticket hq ha ht)
    apply price_add _ Rat.le_refl
    exact (show ∀ x z : Rat, 0 ≤ x → 0 ≤ z → x ≤ (1+2*z)*x by
      intro x z hx hz
      have := Rat.mul_nonneg hz hx
      grind) _ _ hp hz
  | false =>
    rw [if_neg (by simp [ha])] at ht
    apply Rat.le_trans (t.regional_ticket hq ht)
    rw [Rat.mul_add]
    apply price_add Rat.le_refl
    exact Rat.mul_le_mul_of_nonneg_right (price_add Rat.le_refl hw)
      (rs_nonneg (fun i hi => Rat.mul_nonneg (h.local_rate_nn hm q _ hi) (i.extra_nn H d)))

theorem earned_upper (hi : H.TrialInput d M s L W C F z) (hw' : w ≤ 1)
    (hf : F ≤ C+rs (H.discounted d (H.trialBook L a D) m) (Link.length H d)) :
    earned (H.trialBook L a D) m ≤ 11*z*W := by
  have hh := Rat.le_trans (hr.offers.price t.regional_layout.unique)
    (rs_mono fun _ hq => t.envelope_bound h hm hz hw hr hq)
  exact (show ∀ f c p g r k : Rat, f ≤ c+p → p+g ≤ r → c+r-f ≤ k → g ≤ k by intros; grind)
    _ _ _ _ _ _ hf hh (t.trial_margin h hm hi hz hw hw')
end TrialPlan
end ConstrainedForest.Instance.TrailSystem

import CapacityPrices
/-! The full-tree cost envelope and its slack against the current incumbent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (z : Rat)

variable {H d M L a q z} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {W C F w : Rat} {b : I.Cut → Bool}
    {D : Branch I.n → Book I.n}
namespace TrialPlan
variable (t : H.TrialPlan d M L a z D)
include t

theorem whole_trial (h : H.Placed d y) (hm : H.Ready M) (hi : H.TrialInput d M s L W C F z)
    (hz : 0 ≤ z) (hw : 2*z ≤ w) (hw' : w ≤ 1) :
    C + rs (H.trialBook L a D) (fun q => H.envelope d M (later L a D) q z w) ≤
      (1+10*z)*W ∧ W-F ≤ z*W := by
  obtain ⟨hb,he⟩ := t.trial_base_bound h hm
  unfold envelope
  rw [rs_add,rs_smul,rs_smul,← Rat.add_assoc]
  exact whole_trial_arith hz (by grind) (by grind) hw' hi.positive hi.pre he
    (h.extra_bound hm).1 hi.total hb (t.extra_total h hm)

theorem trial_margin (h : H.Placed d y) (hm : H.Ready M) (hi : H.TrialInput d M s L W C F z)
    (hz : 0 ≤ z) (hw : 2*z ≤ w) (hw' : w ≤ 1) :
    C + rs (H.trialBook L a D) (fun q => H.envelope d M (later L a D) q z w) - F ≤
      11*z*W := by
  obtain ⟨ht,hf⟩ := t.whole_trial h hm hi hz hw hw'
  exact (show ∀ b x v u : Rat, b ≤ (1+10*x)*v → v-u ≤ x*v → b-u ≤ 11*x*v by
    intros; grind) _ _ _ _ ht hf

end TrialPlan
end ConstrainedForest.Instance.TrailSystem

#print axioms ConstrainedForest.Instance.TrailSystem.TrialPlan.whole_trial

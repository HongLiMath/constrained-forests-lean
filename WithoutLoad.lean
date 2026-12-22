import ParentProduct
/-! Accounting for all exterior sources except a given merger reserves its full local capacity. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

namespace TrialPlan
variable (t : H.TrialPlan d M L a z D) (h : H.Placed d y) (hm : H.Ready M)
    (hw : 2*z ≤ w) (hw' : 0 ≤ w)
    (hr : H.Rates d M (H.trialBook L a D) (later L a D) z w m)
    (hv : v ∈ H.trialBook L a D)
include t h hm hw hw' hr hv

theorem without_load (q : Branch I.n) {f : Link I → Rat} (hf : Nonnegative (H.inventory d M) f) :
    (outsideLaw (without (H.trialBook L a D) v) q m).mean (fun U => rs U f) +
      (1+w)*H.localSpend d M v f ≤ (1+w)*H.spend d M f := by
  have hn : 0 ≤ 1+w := by grind
  have hx : ∀ r ∈ without (H.trialBook L a D) v, (externalOne q m r).Valid := by
    intro r hq
    rw [externalOne]
    split
    · exact valid_pure _
    · exact (hr _ (mem_without.mp hq).1).valid.push _
  rw [outsideLaw,gather_spend hx]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (h.owned_bound hm t.pass.after hf) hn)
  rw [← region_spend t.pass.after M (later L a D),←rs_smul,←trialBook,
    ←rs_omit t.regional_layout.unique hv]
  apply price_add _ Rat.le_refl
  apply rs_mono
  intro r hr'
  have hs : Nonnegative (H.localList d M r) f := fun i hi => hf _ (List.mem_filter.mp hi).1
  rw [externalOne]
  split
  · rw [mean_pure,rs_nil]
    exact Rat.mul_nonneg hn (rs_nonneg fun i hi =>
      Rat.mul_nonneg (h.local_rate_nn hm r _ hi) (hs _ hi))
  · rw [mean_push]
    exact (hr.ceiling h hm hw (mem_without.mp hr').1).loads f hs

theorem without_upper (q : Branch I.n) {f : Link I → Rat} (hf : Nonnegative (H.inventory d M) f) :
    (outsideLaw (without (H.trialBook L a D) v) q m).mean (fun U => rs U f) ≤
      (1+w)*H.spend d M f := by
  have he : 0 ≤ (1+w)*H.localSpend d M v f :=
    Rat.mul_nonneg (by grind) (rs_nonneg fun i hi =>
      Rat.mul_nonneg (h.local_rate_nn hm v _ hi) (hf _ (List.mem_filter.mp hi).1))
  exact (show ∀ a b c : Rat, a+b ≤ c → 0 ≤ b → a ≤ c by intros;grind)
    _ _ _ (t.without_load h hm hw hw' hr hv q hf) he

end TrialPlan
end ConstrainedForest.Instance.TrailSystem

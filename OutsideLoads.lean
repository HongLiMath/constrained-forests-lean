import OutsideLaw
/-! The entire exterior of any fixed merger respects the common marginal bound. -/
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
    (hw : 2*z ≤ w) (hw' : 0 ≤ w)
    (hr : H.Rates d M (H.trialBook L a D) (later L a D) z w m)
include t h hm hw hw' hr

theorem outside_load (q : Branch I.n) {f : Link I → Rat} (hf : Nonnegative (H.inventory d M) f) :
    (outsideLaw (H.trialBook L a D) q m).mean (fun U => rs U f) ≤
      (1+w)*H.spend d M f := by
  have hn : 0 ≤ 1+w := by grind
  have hv : ∀ r ∈ H.trialBook L a D, (externalOne q m r).Valid := by
    intro r hq
    rw [externalOne]
    split
    · exact valid_pure _
    · exact (hr _ hq).valid.push _
  rw [outsideLaw,gather_spend hv]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (h.owned_bound hm t.pass.after hf) hn)
  rw [← region_spend t.pass.after M (later L a D),←rs_smul]
  apply rs_mono
  intro r hr'
  have hs : Nonnegative (H.localList d M r) f := fun i hi => hf _ (List.mem_filter.mp hi).1
  rw [externalOne]
  split
  · rw [mean_pure,rs_nil]
    exact Rat.mul_nonneg hn (rs_nonneg fun i hi =>
      Rat.mul_nonneg (h.local_rate_nn hm r _ hi) (hs _ hi))
  · rw [mean_push]
    exact (hr.ceiling h hm hw hr').loads f hs

theorem outside_arrivals (q : Branch I.n) (A : I.Cut) :
    (outsideLaw (H.trialBook L a D) q m).mean (fun U => arrivals U A) ≤
      (1+w)*H.bar d M A := by
  rw [←H.market_cut,←H.spend_eval]
  exact t.outside_load h hm hw hw' hr q (fun _ _ => ind_nonneg _)
end TrialPlan
end ConstrainedForest.Instance.TrailSystem

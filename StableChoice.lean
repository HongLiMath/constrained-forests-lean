import ExternalDebit
/-! A participating stable merger in the actual trial has both usable-pair and leaf guarantees. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

structure StableChoice (m : Branch I.n → Law (Draw I)) : Prop extends H.StableNode d M j q where
  uses : 3 ≤ q.kids.length →
    Promised q m (secondPower 8) (safeEdges q.kids (H.secondGraph d M j q))
  leaf : 3 ≤ q.kids.length → ∀ A ∈ q.kids,
    secondPower 8 ≤ (m q).event (fun x => decide (arrivals x.full A=1))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondRound
variable (z : H.SecondRound d M L a N j s W C F)
include z

theorem choice (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q)
    (hs : levelStable (H.bar d M) heightAt q j=true) :
    H.StableChoice d M j r (H.secondSources d M L a N j) := by
  obtain ⟨hv,hu⟩ := z.stable_funded hq ha hr hs
  refine ⟨hv,hu.promised z.recovery (z.stable_draw hq ha hr hs),?_⟩
  intro hk A hA
  rw [z.stable_draw hq ha hr hs]
  exact hu.leaf_chance z.recovery hv.intact hk hA

omit z in
theorem threshold_product (j : Nat) :
    secondPower 20 ≤ secondPower 8*secondPower 8*heightAt j ∧
    secondPower 20 ≤ secondPower 8*heightAt j*heightAt j := by
  have hp := Rat.le_trans (sp_anti (show 1 ≤ 8 by decide)) (height_ge j)
  have h2 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left hp (sp_nn 8)) (height_nn j)
  have h3 : secondPower 20 ≤ secondPower 8*secondPower 8*heightAt j := by
    rw [←sp_add]
    exact Rat.le_trans (sp_anti (show 16+1 ≤ 20 by decide)) (by
      rw [sp_add];exact Rat.mul_le_mul_of_nonneg_left (height_ge j) (sp_nn _))
  exact ⟨h3,Rat.le_trans h3 h2⟩

end SecondRound
end ConstrainedForest.Instance.TrailSystem

import SecondRates
/-! Single-level rejections and the stable success bound for all mergers of arity at least six. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondRound
variable (z : H.SecondRound d M L a N j s W C F)
include z

theorem rejection (hf : F ≤ C+H.secondCost d M L a N j) :
    rs L (fun q => if H.secondUndo d M L a N j q then q.weight else 0) ≤
      264*secondPower 80*W := by
  have hh := z.pass.trial_bound z.arena z.input (Rat.le_of_lt kappa_pos)
    (Rat.mul_le_mul_of_nonneg_left (height_kappa j) (by decide +kernel))
    (height_bounds j).2.2.2.2.2.1 z.rates hf (sp_pos 20) (by decide +kernel : (0:Rat) ≤ 24)
    (fun _ hq ha => Rat.natCast_le_natCast.mpr (z.start.arity _ hq ha))
  apply Rat.le_of_mul_le_mul_left _ (sp_pos 20)
  apply Rat.le_trans hh
  change 24*(11*secondPower (20+80)*W) ≤ _
  rw [sp_add]
  exact (show ∀ x y w : Rat, 24*(11*(x*y)*w) ≤ x*(264*y*w) by
    intro x y w;rw [show 24*(11*(x*y)*w)=x*(264*y*w) by grind];exact Rat.le_refl) _ _ _

theorem six (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q)
    (hs : levelStable (H.bar d M) heightAt q j=true) (hk : 6 ≤ r.kids.length) :
    H.secondUndo d M L a N j q=true := by
  obtain ⟨hv,hu⟩ := z.stable_funded hq ha hr hs
  have hh := z.pass.paid_pair z.arena.placed z.arena.ready z.rates (z.enabled hq ha hr).2
    (Rat.mul_le_mul_of_nonneg_left (height_kappa j) (by decide +kernel))
    (Rat.mul_nonneg (by decide +kernel) (height_nn _)) (height_bounds j).2.2.2.1
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (surplus_upper hv.parent) (by decide +kernel))
      (height_bounds j).2.2.1) hu z.recovery (z.stable_draw hq ha hr hs)
    (hv.sparse.stable_evades hv.intact hk)
  apply flag_iff.mpr
  refine ⟨ha,r,hr,Rat.le_trans ?_ hh⟩
  apply Rat.le_of_mul_le_mul_right _ (by decide +kernel : (0:Rat)<4)
  rw [Rat.div_mul_cancel (by decide +kernel)]
  exact (show ∀ x y : Rat, 0 ≤ x → 1000000000*x ≤ y → x*4 ≤ y by intros;grind)
    _ _ (sp_nn _) (sp_gap (by decide))

end SecondRound
end ConstrainedForest.Instance.TrailSystem

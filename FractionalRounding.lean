import FractionalSeed
/-! Direct conversion of a point satisfying the original three row families, with no budget search. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet

namespace Subroutines
variable (R : Subroutines) {I : Instance}

def convert (x : I.Point) (h : I.Relaxation x) : I.Forest :=
  if (I.N:Rat)*(gain*gain)<1 then I.seed h.full
  else match R.round I x with
       | .inl F => I.candidate (I.seed h.full) F
       | .inr _ => I.seed h.full

variable {R} (hr : R.External)
include hr

theorem External.fractional (x : I.Point) (h : I.Relaxation x) :
    let F := R.convert x h
    I.feasible F.edges ∧ I.acyclic F.edges ∧ I.cost F.edges ≤ (2-halfPow (10^39))*I.weight x := by
  refine ⟨(R.convert x h).covers,(R.convert x h).tree,?_⟩
  change (R.convert x h).value ≤ (2-ε₀)*I.weight x
  have ho := h.nonnegative
  obtain ⟨hg,hs,_,he⟩ := gain_bounds
  unfold convert
  split
  next hsml =>
    rcases I.seed_fractional h.full h with hv | ⟨ht,hc⟩
    · rw [hv]
      exact Rat.mul_nonneg (Rat.le_trans (by decide : (0:Rat) ≤ 1) ratio_range.1) ho
    · exact ratio_small he ho ht I.t_le hsml hc
  next hn =>
    have gate := Rat.not_lt.mp hn
    have ha := hr.rounds I x h.box gate
    cases heq : R.round I x with
    | inl F =>
      rw [heq] at ha
      have hf : I.feasible F := ha.1
      have hc := telescope hg hs ha.2
      have hz := Rat.le_of_lt (Rat.inv_pos.mpr I.size_pos)
      have hi := Rat.mul_inv_cancel (I.N:Rat) (Rat.ne_of_gt I.size_pos)
      have hu : 10*I.weight x ≤ (10+gain)*I.weight x :=
        Rat.mul_le_mul_of_nonneg_right ((show ∀ g : Rat, 0 < g → 10 ≤ 10+g by
          intros; grind) _ hg) ho
      exact Rat.le_trans (I.candidate_cost (I.seed h.full) F hf)
        (ratio_large hg hs he ho I.size_pos hz hi gate hu hu ho h.grid hc)
    | inr r =>
      rw [heq] at ha
      exact False.elim (Rat.not_lt.mpr (h.rows ha.1) ha.2)

#print axioms External.fractional
#print axioms ratio_range
end Subroutines
end ConstrainedForest.Instance

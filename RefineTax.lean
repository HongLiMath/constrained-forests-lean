import RefineLevels
/-! Each replacement selects exactly k−1 links of its price. Its base cost is invariant. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

namespace Refinement
variable (h : Refinement q L) (hl : q.Legal)
include h hl
theorem steps : rs L (fun r => r.k-1) = q.k-1 := by
  have hs := h.balance hl (fun _ => 1)
  simp only [rs_const,Rat.mul_one] at hs
  rw [rs_sub,rs_const,Rat.mul_one] at hs
  rw [rs_sub,rs_const,Rat.mul_one]
  unfold Branch.k
  grind

theorem charge (f : Rat → Rat) : rs L (fun r => r.tax f) = q.tax f := by
  calc
    _ = rs L (fun r => (r.k-1)*f q.p) := by
      apply rs_congr
      intro r hr
      have he : r.p = q.p := (h.member _ hr).2.2
      rw [Branch.tax,he]
    _ = _ := by rw [rs_mul,h.steps hl]; rfl

theorem fixed : base L = q.tax id := h.charge hl id

theorem count : (L.length:Rat) ≤ q.k-1 := by
  rw [← h.steps hl]
  have ht : rs L (fun _ => 1) = (L.length:Rat) := by rw [rs_const,Rat.mul_one]
  rw [← ht]
  apply rs_mono
  intro r hr
  have := (h.member _ hr).2.1.arity_ge
  grind

theorem upper_weight (hp : 0 ≤ q.p) : rs L Branch.weight ≤ 2*q.tax id := by
  rw [← h.charge hl id,← rs_smul]
  apply rs_mono
  intro r hr
  obtain ⟨_,hd,he⟩ := h.member _ hr
  change r.p = q.p at he
  exact (hd.weight_bound (he.symm ▸ hp)).2
end Refinement
end ConstrainedForest.Strata

import RefineTax
/-! An inserted block contributes its excess twice, at the unchanged price. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

namespace Refinement
variable (h : Refinement q L) (hl : q.Legal) {G : Near.Graph n} {z : Rat}
include h hl

theorem cost_eq (G : Near.Graph n) (he : L = r::R) (ht : r.top = q.top) :
    rs L (cost G) = cost G q + 2*q.p*rs R (fun a => excess G a.top) := by
  have hb : rs L (fun a => excess G a.top) - rs L (income G) =
      excess G q.top - income G q := by
    rw [← rs_sub]
    exact h.balance hl (excess G)
  have hc : rs L (cost G) =
      q.p * (rs L (income G) + rs L (fun a => excess G a.top)) := by
    rw [← rs_add,← rs_smul]
    apply rs_congr
    intro a ha
    have hp : a.p = q.p := (h.member _ ha).2.2
    rw [cost,hp]
  rw [hc,cost]
  have hs : rs L (fun a => excess G a.top) =
      excess G q.top + rs R (fun a => excess G a.top) := by rw [he,rs_cons,ht]
  rw [hs] at hb ⊢
  have hu : rs L (income G) = income G q + rs R (fun a => excess G a.top) := by grind
  rw [hu]
  grind

theorem cost_bound (hp : 0 ≤ q.p) (hz : 0 ≤ z)
    (hx : ∀ a ∈ L, a.top ≠ q.top → excess G a.top ≤ z) :
    rs L (cost G) ≤ cost G q+2*z*q.weight := by
  obtain ⟨r,R,he,ht,_⟩ := h.top hl
  rw [h.cost_eq hl G he ht]
  have hr : (R.length:Rat) ≤ q.k := by
    have hc := h.count hl
    rw [he,List.length_cons,Rat.natCast_add] at hc
    grind
  have hn := h.preorder
  rw [he,List.pairwise_cons] at hn
  have hs : rs R (fun a => excess G a.top) ≤ rs R (fun _ => z) := by
    apply rs_mono
    intro a ha
    exact hx a (he.symm ▸ List.mem_cons_of_mem r ha)
      (fun hh => (hn.1 _ ha).1 (ht.trans hh.symm))
  rw [rs_const] at hs
  have := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans hs (Rat.mul_le_mul_of_nonneg_right hr hz)) hp
  unfold Branch.weight
  grind
end Refinement
end ConstrainedForest.Strata

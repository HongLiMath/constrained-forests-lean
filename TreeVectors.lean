import ContractMask
/-! The reverse direction of the tree-polytope characterization. -/
set_option autoImplicit false
namespace ConstrainedForest.Ends
open Planar Kruskal Strata BSet
variable {α : Type} {n : Nat} {E : Ends n α} {P A : Mask n} {B : Group n}
    {xs t : List α} {r : α → Rat} {m : Law (List α)}

theorem tree.inside (h : E.tree P B t) (hc : ClosedOn P B A) (hl : Live A) :
    rs t (fun e => ind (E.within A e)) ≤ B.rank A - 1 := by
  let D := B.contractSet A
  have hp : Live P := by obtain ⟨x,hx⟩ := hl; exact ⟨x,hc.1 _ hx⟩
  have hs := (h.2.1.coarser (B.finer_contract A)).cross.count
    (fun _ hi => h.1 _ (List.mem_filter.mp hi).1) hp
  have he : rs t (fun e => ind (E.within A e)) + rs t (fun e => ind (E.openEdge D e)) ≤
      (t.length:Rat) := by
    rw [← rs_add,← Rat.mul_one (t.length:Rat),← rs_const]
    apply rs_mono
    intro e _
    cases hx : E.within A e with
    | false => rw [ind_false,Rat.zero_add]; exact ind_le _
    | true =>
      obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp hx
      simp [openEdge,D,hc.together hx hy,Rat.le_refl]
  rw [rs_ind,rs_ind] at he
  rw [rs_ind]
  have hr := hc.rank_loss hl
  have hk := h.2.2
  unfold D at he
  grind

theorem tree.vector (h : E.tree P B t) : E.SpanningVector P B t (fun _ => 1) := by
  refine ⟨fun _ _ => by decide +kernel,?_,?_⟩
  · rw [rs_const,Rat.mul_one]
    have := h.2.2
    grind
  · intro S hc hl
    simp only [internal,Rat.one_mul]
    exact h.inside hc hl

theorem vector_of_distribution (hm : m.Valid) (hs : m.Supports (E.tree P B))
    (hn : Nonnegative xs r) (he : ExactMargins xs r m) : E.SpanningVector P B xs r := by
  refine ⟨hn,?_,?_⟩
  · have ht := he (fun _ => 1)
    simp only [Rat.mul_one,rs_const] at ht
    rw [← ht,← hm.constant (B.rank P-1)]
    apply Law.mean_congr
    intro i hi
    have := (hs _ hi).2.2
    grind
  · intro S hc hl
    rw [internal,← he]
    exact hm.upper fun _ hi => (hs _ hi).inside hc hl
end ConstrainedForest.Ends

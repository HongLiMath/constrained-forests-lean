import BinaryPacking
/-! The internal-set inequalities imply the crossing inequalities,
also after identifying any initial partition of the vertices. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Planar Strata BSet
variable {n : Nat} {α : Type} {P A : Mask n} {B D : Group n}
def ClosedOn (P : Mask n) (B : Group n) (A : Mask n) :=
  sub A P ∧ ∀ x y, A x = true → P y = true → B.cell x y = true → A y = true

theorem Blocks.slice_closed (h : B.refines D) (ha : A ∈ D.slices P) : ClosedOn P B A := by
  refine ⟨(D.slice_division P).below _ ha,?_⟩
  intro x y hx hy he
  rw [← (Blocks.slice_center ha hx).2]
  exact Blocks.in_slice.mpr ⟨hy,h _ _ he⟩

theorem Blocks.rank_subdivide (h : B.refines D) (P : Mask n) :
    rs (D.slices P) B.rank = B.rank P := by
  apply (D.slice_division P).rank_sum
  intro A ha C hc x y hx hy he
  exact (D.slice_division P).separate _ ha _ hc y
    ((slice_closed h ha).2 x y hx ((D.slice_division P).below _ hc _ hy) he) hy

namespace Ends
variable (E : Ends n α) (P : Mask n) (B : Group n) (xs : List α) (r : α → Rat)
def within (A : Mask n) (e : α) := A (E.left e) && A (E.right e)
def internal (A : Mask n) := rs xs (fun e => r e*ind (E.within A e))
structure SpanningVector : Prop where
  nonneg : Nonnegative xs r
  total : rs xs r = B.rank P-1
  subset : ∀ A, ClosedOn P B A → Live A → E.internal xs r A ≤ B.rank A-1

variable {E P B xs r}
theorem partition_inside (hs : E.supported P xs) (hd : ¬ One P D) (r : α → Rat) :
    rs (D.slices P) (E.internal xs r) = rs xs r - E.between D xs r := by
  unfold internal between
  rw [rs_swap (D.slices P) xs (fun A e => r e*ind (E.within A e)),← rs_sub]
  apply rs_congr
  intro i hi
  obtain ⟨hx,hy⟩ := hs i hi
  have he := (Blocks.quotient_legal hd).both_sum (some (E.left i)) (some (E.right i))
  have hw : (D.quotientBranch P).owns (some (E.left i)) (some (E.right i)) =
      E.openEdge D i := by
    apply Bool.eq_iff_iff.mpr
    rw [Blocks.quotient_owns hd,fresh_iff]
    simp [hx,hy]
  rw [hw] at he
  change ind (E.openEdge D i) = ind (P (E.left i) && P (E.right i)) -
    rs (D.slices P) (fun A => ind (E.within A i)) at he
  rw [hx,hy] at he
  rw [rs_smul,he]
  simp only [Bool.and_self,ind_true]; grind

theorem SpanningVector.cover (h : E.SpanningVector P B xs r) (hs : E.supported P xs) :
    E.Cover P B xs r 0 := by
  intro D hc hd
  have ht := rs_mono (xs:=D.slices P)
    (fun A ha => h.subset A (Blocks.slice_closed hc ha) ((D.slice_division P).live _ ha))
  have hk : ((D.slices P).length : Rat) = D.rank P := D.quotient_rank P
  rw [partition_inside hs hd,h.total,rs_sub,Blocks.rank_subdivide hc,rs_const,Rat.mul_one,hk] at ht
  grind
end Ends
end ConstrainedForest

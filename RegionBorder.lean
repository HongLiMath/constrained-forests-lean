import ContractLayout
/-! Retain a participant and each of its immediate children. The root is always retained. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

def border (P : Mask n) (D : Book n) (a : Mask n → Bool) (A : Mask n) : Bool :=
  decide (A=P) || a A || D.any (fun q => a q.top && decide (A ∈ q.kids))

def regions (P : Mask n) (D : Book n) (a : Mask n → Bool) :=
  squash (border P D a) D

variable {D : Book n} {a keep : Mask n → Bool}
theorem border_iff : border P D a A = true ↔
    A=P ∨ a A = true ∨ ∃ q ∈ D, a q.top = true ∧ A ∈ q.kids := by
  simp only [border,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_iff,or_assoc]

namespace History
variable (d : History u P D)
include d

theorem keeps (h : keep A = true) : frontier keep D A = [A] := by
  by_cases he : ∃ q ∈ D, q.top = A
  · obtain ⟨q,hq,rfl⟩ := he
    rw [d.front_eq hq,if_pos h]
  · exact read_empty _ _ (fun q hq hx => he ⟨q,hq,hx⟩)

theorem fixed_wide (hq : q ∈ D) (ha : a q.top = true) : widen (border P D a) D q = q := by
  have he : q.kids.flatMap (frontier (border P D a) D) = q.kids.flatMap (fun A => [A]) := by
    apply flat_congr
    intro A hA
    exact d.keeps (border_iff.mpr (.inr (.inr ⟨q,hq,ha,hA⟩)))
  rw [widen,he]
  simp

theorem regional (a : Mask n → Bool) :
    Layout (ZeroOn u) (Survives (border P D a) D) P (regions P D a) :=
  d.contracted (border_iff.mpr (.inl rfl))

theorem unchanged (ha : a q.top = true) : q ∈ regions P D a ↔ q ∈ D := by
  rw [regions,in_squash]
  constructor
  · rintro ⟨r,hr,_,rfl⟩
    rw [d.fixed_wide hr (show a r.top = true from ha)]
    exact hr
  · intro hq
    exact ⟨q,hq,border_iff.mpr (.inr (.inl ha)),(d.fixed_wide hq ha).symm⟩
end History
end ConstrainedForest.Strata

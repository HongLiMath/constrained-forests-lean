import ChildSegments
/-! Local tied-price substitutions preserve all pairwise price certificates. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

theorem Branch.Legal.strict_child (hl : q.Legal) (ha : A ∈ q.kids) : A ≠ q.top := by
  have he := hl.smaller hl.many ha
  intro hh
  rw [hh] at he
  exact Nat.lt_irrefl _ he

theorem Refinement.keep (hl : q.Legal) : Refinement q [q] := Layout.sole hl rfl fun _ ha => ha

namespace Refinement
variable (h : Refinement q L) (hl : q.Legal)
include h
theorem respects (hr : r ∈ L) (ha : A ∈ r.kids) {x : Fin n} (hx : A x = true) :
    ∃ D ∈ q.kids, D x = true ∧ sub D A := by
  obtain ⟨_,ha',_⟩ := h.child_tree hr ha
  exact ha'.end_at hx

theorem level (hu : Levelled u q) (hr : r ∈ L) : Levelled u r := by
  obtain ⟨hs,hd,he⟩ := h.member _ hr
  change r.p=q.p at he
  refine ⟨he.symm ▸ hu.pos,?_,?_⟩
  · intro x y hx hy
    rw [he]
    exact hu.close _ _ (hs x hx) (hs y hy)
  · intro A ha B hb hn x y hx hy
    obtain ⟨D,hd',hx',ht⟩ := h.respects hr ha hx
    obtain ⟨E,he',hy',hw⟩ := h.respects hr hb hy
    have hne : D ≠ E := by
      rintro rfl
      exact hn (hd.separate _ ha _ hb x hx (hw x hx'))
    rw [he]
    exact hu.apart _ hd' _ he' hne _ _ hx' hy'

include hl
theorem top : ∃ r R, L=r::R ∧ r.top=q.top ∧ r.p=q.p := by
  have aux : ∀ {X : Mask n} {K : Book n},
      Layout (fun A => A ∈ q.kids) (fun r => r.p=q.p) X K →
      X = q.top → ∃ r R, K=r::R ∧ r.top=q.top ∧ r.p=q.p := by
    intro X K hk he
    cases hk with
    | leaf _ ht => exact False.elim (hl.strict_child ht he)
    | @node r f _ hp _ => exact ⟨r,_,rfl,he,hp⟩
  exact aux h rfl

theorem balance (f : Mask n → Rat) : rs L (fun r => f r.top-rs r.kids f) =
    f q.top - rs q.kids f := by
  rw [h.telescoping hl.toDivision (fun _ ha => ha) f,hl.tip_top]
end Refinement
end ConstrainedForest.Strata

import RegionDegree
/-! Split a charge on a rooted subtree into the top charge and all its child subtrees. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


def inKid (R : Book n) (A : Mask n) := R.filter fun q => coveredBy q.top A
theorem inKid_iff : q ∈ inKid R A ↔ q ∈ R ∧ sub q.top A := belowList_iff

theorem Branch.Legal.one_child (hl : r.Legal) (hq : q.Legal)
    (A : Mask n) (ha : A ∈ r.kids) (hs : sub q.top A) (x : Rat) :
    rs r.kids (fun B => if coveredBy q.top B then x else 0)=x := by
  rw [rs_single hl.unique ha,if_pos (covered_iff.mpr hs)]
  exact fun B hb hn => if_neg fun he => hn (same_child hl hb ha hq (covered_iff.mp he) hs)

theorem Branch.Legal.all_counts (hl : r.Legal)
    (hc : ∀ q ∈ R, q.Legal ∧ q.Under r) :
    rs r.kids (fun A => ((inKid R A).length:Rat))=(R.length:Rat) := by
  have he (A : Mask n) : ((inKid R A).length:Rat)=rs R (fun q =>
      if coveredBy q.top A then (1:Rat) else 0) := by
    rw [inKid,←rs_ind]
    apply rs_congr
    intro q _
    cases coveredBy q.top A <;> rfl
  simp only [he]
  rw [rs_swap]
  have h1 : rs R (fun _ => (1:Rat))=(R.length:Rat) := by rw [rs_const,Rat.mul_one]
  rw [←h1]
  apply rs_congr
  intro q hq
  obtain ⟨ht,A,ha,hs⟩ := hc q hq
  exact hl.one_child ht A ha hs 1

theorem Layout.all_children (h : Layout tip rule P L) (hr : r ∈ L)
    (f : Branch n → Rat) :
    branchSum L r.top f=rs r.kids (fun A => branchSum L A f)+f r := by
  rw [←branch_erase L r.top h.unique hr (sub_refl _) f]
  congr 1
  unfold branchSum
  rw [rs_swap r.kids]
  apply rs_congr
  intro q hq
  dsimp only
  have hl := (h.member _ hr).2.1
  by_cases he : q=r
  · subst q
    rw [if_pos (covered_iff.mpr (sub_refl _)),if_pos rfl]
    symm
    apply rs_eq_zero
    intro A ha
    exact if_neg fun hn => hl.strict_child ha
      (BSet.ext fun _ => ⟨hl.below _ ha _,covered_iff.mp hn _⟩)
  rw [if_neg he]
  split
  next hs =>
    obtain ⟨A,ha,ht⟩ := h.descendant hq hr he (covered_iff.mp hs)
    exact (hl.one_child (h.member _ hq).2.1 A ha ht _).symm
  next hs =>
    symm
    exact rs_eq_zero fun _ ha => if_neg fun hu =>
      hs (covered_iff.mpr (sub_trans (covered_iff.mp hu) (hl.below _ ha)))
end ConstrainedForest.Strata

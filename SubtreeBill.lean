import WingWidths
/-! A linear sum over a subtree can be read without rebuilding the sample. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {F : Branch n → Graph (Fin n)} {D : Book n} {keep : Mask n → Bool}

def coveredBy (A B : Mask n) := (verts A).all B
theorem covered_iff : coveredBy A B=true ↔ sub A B := by
  simp only [coveredBy,List.all_eq_true,mem_verts,sub]
def branchSum (L : Book n) (A : Mask n) (f : Branch n → Rat) :=
  rs L (fun q => if coveredBy q.top A then f q else 0)

theorem branch_mono (hs : sub A B) {f : Branch n → Rat} (hn : Nonnegative L f) :
    branchSum L A f ≤ branchSum L B f := by
  apply rs_mono
  intro q hq
  dsimp only
  split
  · rename_i ha
    rw [if_pos (covered_iff.mpr (sub_trans (covered_iff.mp ha) hs))]
    exact Rat.le_refl
  · split
    · exact hn q hq
    · exact Rat.le_refl

theorem branch_nn (A : Mask n) {f : Branch n → Rat} (hn : Nonnegative L f) :
    0 ≤ branchSum L A f := by
  unfold branchSum
  apply rs_nonneg
  intro q hq
  split
  · exact hn _ hq
  · exact Rat.le_refl

theorem Layout.descendant (h : Layout tip rule P L) (hq : q ∈ L)
    (hr : r ∈ L) (hne : q ≠ r) (hs : sub q.top r.top) : q.Under r := by
  have hl := (h.member _ hq).2.1
  rcases h.position hq hr with he|hu|⟨A,ha,hh⟩|hd
  · contradiction
  · exact hu
  · exact False.elim (hl.strict_child ha (BSet.ext fun i =>
      ⟨hl.below _ ha i,sub_trans hs hh i⟩))
  · obtain ⟨x,hx⟩ := hl.nonempty
    exact False.elim (Bool.noConfusion ((hd x hx).symm.trans (hs x hx)))

theorem Layout.branch_step (h : Layout tip rule P L) (hr : r ∈ L)
    (ha : A ∈ r.kids) {f : Branch n → Rat}
    (hz : ∀ B ∈ r.kids, B≠A → ∀ q ∈ L, sub q.top B → f q=0) :
    branchSum L r.top f = branchSum L A f + f r := by
  have hl := (h.member _ hr).2.1
  have hne : ¬sub r.top A := fun hs => hl.strict_child ha
    (BSet.ext fun i => ⟨hl.below _ ha i,hs i⟩)
  have he : rs L (fun q => (if coveredBy q.top r.top then f q else 0) -
      (if coveredBy q.top A then f q else 0)) = f r := by
    rw [rs_single h.unique hr]
    · simp [covered_iff,sub_refl,hne];grind
    intro q hq hd
    by_cases hc : sub q.top A
    · simp only [if_pos (covered_iff.mpr hc),if_pos (covered_iff.mpr (sub_trans hc (hl.below _ ha)))]
      grind
    rw [if_neg (mt covered_iff.mp hc)]
    split
    · rename_i hi
      obtain ⟨B,hb,hs⟩ := h.descendant hq hr hd (covered_iff.mp hi)
      rw [hz B hb (by intro ht;subst B;contradiction) q hq hs]
      grind
    · grind
  rw [rs_sub] at he
  exact (show ∀ x y z : Rat, x-y=z → x=y+z by intros;grind) _ _ _ he
end ConstrainedForest.Strata

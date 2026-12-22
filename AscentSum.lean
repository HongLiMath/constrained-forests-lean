import Ascents
/-! Telescoping an arbitrary potential from one owner up to the root. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


theorem Layout.ascent_at (h : Layout tip rule P L) (hq : q ∈ L) (hr : r ∈ L)
    (F : Mask n → Rat) (hf : F q.top=0) :
    rs r.kids (fun B => if coveredBy q.top B then F r.top-F B else 0) =
      (if coveredBy q.top r.top then F r.top else 0) -
        rs r.kids (fun B => if coveredBy q.top B then F B else 0) := by
  have hl := (h.member _ hr).2.1
  have hk := (h.member _ hq).2.1
  by_cases hu : q.Under r
  · obtain ⟨A,ha,hs⟩ := hu
    have hn (B : Mask n) (hb : B ∈ r.kids) (hd : B≠A) : ¬coveredBy q.top B=true :=
      fun he => hd (same_child hl hb ha hk (covered_iff.mp he) hs)
    rw [rs_single hl.unique ha (fun B hb hd => if_neg (hn B hb hd)),
      rs_single hl.unique ha (fun B hb hd => if_neg (hn B hb hd)),
      if_pos (covered_iff.mpr hs),if_pos (covered_iff.mpr (sub_trans hs (hl.below _ ha))),
      if_pos (covered_iff.mpr hs)]
  · have hn (B : Mask n) (hb : B ∈ r.kids) : ¬coveredBy q.top B=true :=
      fun he => hu ⟨B,hb,covered_iff.mp he⟩
    rw [rs_eq_zero (fun B hb => if_neg (hn B hb)),rs_eq_zero (fun B hb => if_neg (hn B hb))]
    split
    · rename_i he
      have hv : q=r := Classical.byContradiction fun hd => hu (h.descendant hq hr hd (covered_iff.mp he))
      rw [←hv,hf]
      grind
    · grind

theorem Layout.ascent_total (h : Layout (ZeroOn u) rule P L) (hq : q ∈ L)
    (hz : ¬ZeroOn u q.top) (F : Mask n → Rat) (hf : F q.top=0) :
    rs (ascent L q) (fun i => F i.parent.top-F i.child)=F P := by
  let g := fun A => if coveredBy q.top A then F A else 0
  have ht : ∀ A, sub A P → Live A → ZeroOn u A → g A=0 := by
    intro A _ _ he
    have hn : ¬coveredBy q.top A=true := fun hh => hz fun x y hx hy =>
      he x y (covered_iff.mp hh x hx) (covered_iff.mp hh y hy)
    exact if_neg hn
  rw [ascent_sum]
  have hv : g P=F P := if_pos (covered_iff.mpr (h.member _ hq).1)
  exact (rs_congr (fun r hr => h.ascent_at hq hr F hf)).trans ((h.lift_sum g ht).trans hv)
end ConstrainedForest.Strata

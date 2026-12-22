import DeeperChild
/-! Count distinct owners under a merger, separating its own representative from the child contributions. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


variable {i j : Rise n} {v : Branch n}
namespace Layout
variable (h : Layout tip rule P L)
include h

omit h in
theorem at_most_self (hd : R.Nodup) (r : Branch n) :
    rs R (fun q => ind (decide (q=r))) ≤ 1 := by
  by_cases hr : r ∈ R
  · rw [rs_single hd hr (fun q _ hq => by simp [hq])]
    exact ind_le _
  rw [rs_eq_zero (fun q hq => by
    have hh : q ≠ r := fun he => hr (he ▸ hq)
    simp [hh])]
  decide +kernel

theorem count_children (hr : r ∈ L) (hd : R.Nodup)
    (hs : ∀ q ∈ R, q ∈ L ∧ sub q.top r.top) (k : Nat)
    (hu : ∀ A ∈ r.kids, (R.filter (fun q => coveredBy q.top A)).length ≤ k) :
    R.length ≤ 1+r.kids.length*k := by
  have he : rs R (fun _ => 1) ≤ rs R (fun q => ind (decide (q=r)) +
      rs r.kids (fun A => ind (coveredBy q.top A))) := by
    apply rs_mono
    intro q hq
    by_cases hn : q=r
    · rw [decide_eq_true hn,ind_true]
      exact (show ∀ a : Rat, 0 ≤ a → 1 ≤ 1+a by intros;grind) _
        (rs_nonneg fun _ _ => ind_nonneg _)
    obtain ⟨A,ha,hb⟩ := h.descendant (hs _ hq).1 hr hn (hs _ hq).2
    rw [decide_eq_false hn,ind_false,Rat.zero_add]
    have hx := rs_ge (xs:=r.kids) (f:=fun B => ind (coveredBy q.top B))
      (fun _ _ => ind_nonneg _) ha
    dsimp only at hx
    rw [covered_iff.mpr hb,ind_true] at hx
    exact hx
  rw [rs_const,Rat.mul_one,rs_add,rs_swap] at he
  have hh : (R.length:Rat) ≤ 1+rs r.kids (fun _ => (k:Rat)) := by
    refine Rat.le_trans he (price_add (at_most_self hd r) (rs_mono ?_))
    intro A ha
    rw [rs_ind]
    exact_mod_cast hu _ ha
  rw [rs_const] at hh
  exact_mod_cast hh

end Layout
end ConstrainedForest.Strata

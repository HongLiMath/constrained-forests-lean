import TrialPlan
/-! Each retained or inserted top has exactly one original owner, including across equal prices. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Branch n → Book n} {s t : Branch n}
theorem Refining.owner (h : Refining u P L D) (hq : q ∈ L) (hr : r ∈ L)
    (hs : s ∈ D q) (ht : t ∈ D r) (he : s.top=t.top) : q=r := by
  let f := fun a : Branch n => ind (decide (a.top=t.top))
  have hn : ∀ a, 0 ≤ f a := fun _ => ind_nonneg _
  have hm := h.source.mpr ⟨r,hr,ht⟩
  have ha : rs (splice P L D) f = 1 := by
    rw [rs_single h.after.unique hm]
    · simp [f]
    · intro a hx hd
      have hne : a.top ≠ t.top := fun hx' => hd (h.after.top_inj hm hx hx')
      simp [f,hne]
  by_cases hh : q=r
  · exact hh
  have hb : [q,r].Nodup := by simp [hh]
  have hc : InSet L [q,r] := by
    intro a hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> assumption
  have hv := rs_included (f:=fun a => rs (D a) f) hb hc (fun _ _ => rs_nonneg fun _ _ => hn _)
  rw [← h.sum,ha,rs_cons,rs_cons,rs_nil,Rat.add_zero] at hv
  have h1 := rs_ge (f:=f) (fun _ _ => hn _) hs
  have h2 := rs_ge (f:=f) (fun _ _ => hn _) ht
  have h3 : f s = 1 := by simp [f,he]
  have h4 : f t = 1 := by simp [f]
  grind

theorem Layout.head_or_tip (h : Layout tip rule B L) :
    tip B ∨ ∃ q ∈ L, q.top=B := by
  cases h with
  | leaf _ ht => exact Or.inl ht
  | @node q _ _ _ _ => exact Or.inr ⟨q,List.mem_cons_self,rfl⟩
end ConstrainedForest.Strata

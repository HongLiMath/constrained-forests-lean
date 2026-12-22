import ReachBounds
/-! At most one occupied child can prevent finding a safe pair with appreciable avoidance probability. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] {V : List α} {G : Graph α} {w x y : α}
    {f : α → Rat} {a : Rat}

omit [DecidableEq α] in
theorem triple_mass (hn : Nonnegative V f) (hs : rs V f ≤ 1)
    (hw : w ∈ V) (hx : x ∈ V) (hy : y ∈ V) (h1 : x ≠ w) (h2 : y ≠ w) (h3 : x ≠ y) :
    f w+f x+f y ≤ 1 := by
  have hd : [w,x,y].Nodup := by simp [Ne.symm h1,Ne.symm h2,h3]
  have hi : InSet V [w,x,y] := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have hh := Rat.le_trans (rs_included hd hi hn) hs
  rw [rs_cons,rs_cons,rs_cons,rs_nil,Rat.add_zero,←Rat.add_assoc] at hh
  exact hh

theorem Intact.cheap_pair (h : Intact V G) (hm : 3 ≤ V.length) (ha : 0 ≤ a)
    (hn : Nonnegative V f) (hs : rs V f ≤ 1) (ht : ∀ x ∈ V, f x ≤ 1-100*a) :
    ∃ z ∈ V, ∀ w ∈ V, w ≠ z → ∃ x ∈ V, ∃ y ∈ V,
      Adj (safeEdges V G) x y ∧ x ≠ w ∧ y ≠ w ∧ f x+f y ≤ 1-a := by
  by_cases he : ∃ z ∈ V, f z ≤ a
  · obtain ⟨z,hz,hf⟩ := he
    refine ⟨z,hz,?_⟩
    intro w hw hw'
    obtain ⟨y,hy,hy'⟩ := h.avoiding hm hz hw (Ne.symm hw')
    have hh := ht y hy.right
    exact ⟨z,hz,y,hy.right,h.safe hy,Ne.symm hw',hy',by grind⟩
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil V (by intro h;rw [h] at hm;contradiction)
  refine ⟨z,hz,?_⟩
  intro w hw _
  have hf : ¬f w ≤ a := fun hx => he ⟨w,hw,hx⟩
  obtain ⟨x,hx,y,hy,hg,h1,h2⟩ := h.evades_one hm [w] ⟨by simp,fun _ h =>
    (List.mem_singleton.mp h).symm ▸ hw⟩ (by simp)
  simp only [List.mem_singleton] at h1 h2
  have hh := triple_mass hn hs hw hx hy h1 h2 ((safe_iff h.unique).mp hg).ne
  exact ⟨x,hx,y,hy,hg,h1,h2,by grind⟩
end ConstrainedForest.FG

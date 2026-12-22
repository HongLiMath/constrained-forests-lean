import InducedGraph
/-! Arbitrary simultaneous deletion of leaves preserves all cuts of the
remaining tree, including the cases of zero or one remaining vertex. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V W : List α} {T G : Graph α} {v a b : α}

theorem Adj.in_around (h : Adj T v a) : ∃ e ∈ around T v, opposite v e = a := by
  rcases h with h|h
  · exact ⟨(v,a),mem_around.mpr ⟨h,hit_iff.mpr (.inl rfl)⟩,by simp [opposite]⟩
  · exact ⟨(a,v),mem_around.mpr ⟨h,hit_iff.mpr (.inr rfl)⟩,by simp [opposite]⟩

theorem leaf_unique (hl : leaf T v = true) (ha : Adj T v a) (hb : Adj T v b) : a=b := by
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp (show (around T v).length=1 from of_decide_eq_true hl)
  obtain ⟨i,hi,rfl⟩ := ha.in_around
  obtain ⟨j,hj,rfl⟩ := hb.in_around
  simp [he] at hi hj
  rw [hi,hj]

theorem Tree.prune (t : Tree V T) (hw : InSet V W)
    (hl : ∀ v ∈ V, v ∉ W → leaf T v = true) : Joins W T := by
  intro X hx
  let Y : BSet α := fun a => if a ∈ W then X a else
    W.any fun b => decide (Adj T a b) && X b
  have he : ∀ a ∈ V, ∀ b, Adj T a b → a ∉ W →
      Y a = (if b ∈ W then X b else false) := by
    intro a ha b hab hw'
    simp only [Y,if_neg hw']
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
    constructor
    · rintro ⟨c,hc,hac,hxc⟩
      have hc' := leaf_unique (hl _ ha hw') hac hab
      subst c
      simp [hc,hxc]
    · split
      · next hb => exact fun hb' => ⟨b,hb,hab,hb'⟩
      · simp
  have hs : Coherent V T Y := by
    intro a ha b hb hab
    by_cases h : a ∈ W
    · by_cases k : b ∈ W
      · simp [Y,h,k,hx _ h _ k hab]
      · rw [he _ hb _ hab.symm k]; simp [Y,h]
    · rw [he _ ha _ hab h]
      by_cases k : b ∈ W
      · simp [Y,k]
      · rw [he _ hb _ hab.symm k]; simp [h,k]
  intro a ha b hb
  simpa [Y,ha,hb] using t.connected.joins t.support Y hs a (hw _ ha) b (hw _ hb)

end ConstrainedForest.FG

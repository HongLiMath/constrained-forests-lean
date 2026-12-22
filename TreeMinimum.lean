import TreeCharges
/-! Spanning lists meet every crossing-rank constraint. This proves
optimality of the same explicit greedy algorithm used for pricing. -/
set_option autoImplicit false
namespace ConstrainedForest.Ends
open Kruskal Planar Strata
variable {n : Nat} {P : Mask n} {α : Type} {B D : Group n}
    {E : Ends n α} {xs ys es : List α} {w : α → Rat} {e : α}

theorem supported.tail (h : E.supported P (e::xs)) : E.supported P xs :=
  fun _ hi => h _ (List.mem_cons_of_mem _ hi)
theorem connects.rest (h : E.connects P B (e::xs)) (hf : B.refines D)
    (he : E.openEdge D e = false) : E.connects P D xs := by
  intro R hr hn
  obtain ⟨i,hi,hi'⟩ := h R (Blocks.finer_trans hf hr) hn
  rcases List.mem_cons.mp hi with rfl|hi
  · exact False.elim (Bool.noConfusion (he.symm.trans (persist hr hi')))
  · exact ⟨i,hi,hi'⟩

theorem connects.contract (h : E.connects P B (e::xs)) :
    E.connects P (E.merge B e) xs := h.rest (B.refines_join _ _) new_edge

theorem no_edges (h : E.connects P B []) : One P B := by
  apply Classical.byContradiction
  intro hh
  obtain ⟨_,he,_⟩ := h _ B.finer hh
  contradiction

theorem connects.count (h : E.connects P B xs) (hs : E.supported P xs) (hp : Live P) :
    B.rank P ≤ (xs.length:Rat)+1 := by
  induction xs generalizing B with
  | nil =>
    obtain ⟨a,ha⟩ := hp
    rw [B.rank_one ha (fun _ hu => no_edges h a _ ha hu)]
    simp; exact Rat.le_refl
  | cons i xs ih =>
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    cases he : E.openEdge B i with
    | true =>
      obtain ⟨ha,hb⟩ := hs i List.mem_cons_self
      rw [B.rank_join ha hb (fresh_iff.mp he)]
      exact price_add (ih h.contract hs.tail) Rat.le_refl
    | false =>
      have ht := ih (h.rest B.finer he) hs.tail
      exact (show ∀ a b : Rat, a ≤ b+1 → a ≤ b+1+1 by intros; grind) _ _ ht

theorem connects.cross (h : E.connects P B xs) :
    E.connects P B (xs.filter (E.openEdge B)) := by
  intro D hd hn
  obtain ⟨i,hi,he⟩ := h _ hd hn
  exact ⟨i,List.mem_filter.mpr ⟨hi,persist hd he⟩,he⟩

theorem connects.unit_cover (h : E.connects P B xs) (hs : E.supported P xs) (hp : Live P) :
    E.Cover P B xs (fun _ => 1) 0 := by
  intro D hd _
  have hw := (h.coarser hd).cross.count
    (fun _ hi => hs _ (List.mem_filter.mp hi).1) hp
  simp only [between,Rat.one_mul,rs_ind,Rat.add_zero]
  exact (show ∀ a b : Rat, a ≤ b+1 → a-1 ≤ b by intros; grind) _ _ hw

theorem Scan.optimal (h : E.Scan xs w P B es) (hs : E.supported P xs) (hp : Live P)
    (hy : ∀ i ∈ ys, i ∈ xs) (hc : E.connects P B ys) (hw : ∀ i ∈ xs, 0 ≤ w i) :
    rs es w ≤ rs ys w := by
  have he := h.bound hs hp hy (fun _ _ => (by decide +kernel : (0:Rat) ≤ 1))
    Rat.le_refl (hc.unit_cover (fun _ hi => hs _ (hy _ hi)) hp) (.inl rfl) hw (U:=0) Rat.le_refl
  simpa using he

theorem Cover.connects {r : α → Rat} {t : Rat} (h : E.Cover P B xs r t)
    (ht : t < 1) : E.connects P B xs := by
  intro D hd hn
  have h1 := h D hd hn
  apply Classical.byContradiction
  intro hh
  have he : E.between D xs r = 0 := by
    apply rs_eq_zero
    intro i hi
    rw [Bool.eq_false_iff.mpr (show ¬E.openEdge D i = true from fun hx => hh ⟨i,hi,hx⟩),
      ind_false,Rat.mul_zero]
  rw [he] at h1
  exact (show ∀ a t : Rat, 2 ≤ a → a-1 ≤ 0+t → t < 1 → False by
    intros; grind) _ _ (Blocks.two_rank hn) h1 ht

end ConstrainedForest.Ends

import AnchorCells
/-! After charging cells that already contain anchors, every remaining non-leaf receives an anchor from a maximal proper child. -/
set_option autoImplicit false
namespace ConstrainedForest.ShortCover
open BSet
variable {α : Type} {n : Nat} {X Y Z : List α} {i j k : α} {G : List (Fin n)}
    {R : α → BSet (Fin n)} {x y : Fin n}


namespace Separated
variable (h : Separated X R G)
include h
theorem pays_parent (hy : InSet X Y) (hn : ∀ i ∈ Y, ¬Paid X R G i)
    (hi : i ∈ Y) (hj : j ∈ Y) (he : j≠i) (hs : sub (R j) (R i)) :
    Paid Y R G i := by
  classical
  let F := Y.filter (fun k => decide (k≠i ∧ sub (R k) (R i)))
  have hf (k : α) : k ∈ F ↔ k ∈ Y ∧ k≠i ∧ sub (R k) (R i) := by simp [F]
  obtain ⟨k,hk⟩ := argmin_exists (w:=fun k => -mass (R k)) (xs:=F)
    ⟨j,(hf j).mpr ⟨hj,he,hs⟩⟩
  obtain ⟨hky,hki,hks⟩ := (hf k).mp (argmin_spec hk).1
  obtain ⟨y,hg,x,hx,hz,hc⟩ := h.cell_out (hy _ hky) (hn k hky)
  refine ⟨y,hg,(hc i (hy _ hi) (Ne.symm hki)).symm.trans (hks _ hx),?_⟩
  intro l hl hd ht
  apply Bool.eq_false_iff.mpr
  intro ha
  have hne : l≠k := fun he => by rw [he,hz] at ha;contradiction
  have hu := (hc l (hy _ hl) hne).trans ha
  have hb := (h.order _ (hy _ hky) _ (hy _ hl)).resolve_right fun hu' =>
    hu'.elim (fun hw => Bool.noConfusion (hz.symm.trans (hw _ ha)))
      (fun hw => Bool.noConfusion ((hw _ hx).symm.trans hu))
  have hn' : card (R k) < card (R l) := card_strict hb ha hz
  have hm : -mass (R k) ≤ -mass (R l) := (argmin_spec hk).2 _ ((hf _).mpr ⟨hl,hd,ht⟩)
  have hm' : mass (R l) ≤ mass (R k) :=
    (show ∀ a b : Rat, -a ≤ -b → b ≤ a by intros;grind) _ _ hm
  rw [mass_card,mass_card] at hm'
  exact Nat.not_le_of_lt hn' (by exact_mod_cast hm')

theorem unpaid_disjoint (hy : InSet X Y) (hn : ∀ i ∈ Y, ¬Paid X R G i)
    (hz : InSet Y Z) (hp : ∀ i ∈ Z, ¬Paid Y R G i) :
    ∀ i ∈ Z, ∀ j ∈ Z, i≠j → disj (R i) (R j) := by
  intro i hi j hj hd
  have ha := hz _ hi
  have hb := hz _ hj
  rcases h.order _ (hy _ ha) _ (hy _ hb) with hs|hs|he
  · exact False.elim (hp j hj (h.pays_parent hy hn hb ha hd hs))
  · exact False.elim (hp i hi (h.pays_parent hy hn ha hb (Ne.symm hd) hs))
  exact he
end Separated
end ConstrainedForest.ShortCover

import ShopLoop
/-! The positive levels of a run are actually attained by terminal pairs. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat} {P : BSet (Fin n)} {d : Table n}
theorem Least.attained {q : Merge n} (h : Least P d q) (hn : Nonneg P d) :
    bott P d q.a q.b = q.p := by
  have hi := bott_le hn h.left h.right
  rw [← h.fee] at hi
  apply Rat.le_antisymm hi
  apply Rat.not_lt.mp
  intro he
  have hs := le_lt (bott_nonneg hn h.left h.right) he
  have hf : Free P d q.p (q.B.cell q.a) := by
    intro u v hu hv hd
    cases hc : q.B.cell u v with
    | true => exact q.B.stable_cell _ _ _ hc
    | false => exact False.elim (Rat.not_lt.mpr (h.min _ _ hu hv hc) hd)
  have hh := (level_free P d q.p _).mpr hf q.a q.b ((level_iff d h.left h.right hs).mpr he)
  rw [h.fresh,q.B.refl] at hh
  contradiction

theorem two_sites (hn : Nonneg P d) (h : 0 < mst P d) :
    ∃ a b, P a = true ∧ P b = true ∧ 0 < bott P d a b ∧ 0 < d a b := by
  obtain ⟨q,hq,hp⟩ := rs_pos (xs:=run P d) (f:=Merge.p) h
  have he := (run_spec P d).valid _ hq
  exact ⟨_,_,he.left,he.right,by rw [he.attained hn]; exact hp,he.fee ▸ hp⟩

end ConstrainedForest.Kruskal

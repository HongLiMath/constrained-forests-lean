import PathCover
/-! Quantitative estimates for the degree-two region surviving the
removal of irregular positions, their neighbors, and the packed runs. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (V : List α) (T : Graph α)
    (p : α → Bool) (R : List α)
def surviving := V.filter (fun v => interior V T p v && decide (v ∉ R))
def missing (V U : List α) := count V (fun v => decide (v ∉ U))

variable {V T p R} {U : List α}
theorem Tree.neighbor_bound (t : Tree V T) (p : α → Bool) :
    count V (nextTo V T p) ≤ volume V T p := by
  apply Rat.le_trans (between_lower (q:=p) (fun _ _ hx => hx))
  rw [between_rev]
  exact t.upper_between _ _

theorem start_bound (t : Tree V T) (hn : 2 ≤ V.length) (U : List α) :
    ((starts V T U).length:Rat) ≤ 2*missing V U + (leaves V T:Rat) := by
  rw [starts,← count_card]
  exact Rat.le_trans (count_mono (fun _ _ hx => (Bool.and_eq_true _ _ |>.mp hx).2))
    (Rat.le_trans (t.neighbor_bound _) (t.volume_split hn _))

theorem interior_bound (t : Tree V T) (hn : 2 ≤ V.length) (p : α → Bool) :
    count V (fun v => !interior V T p v) ≤
      3*count V (fun v => !p v) + (leaves V T:Rat) := by
  let q := fun v => !p v
  have hh := Rat.le_trans (t.neighbor_bound q) (t.volume_split hn q)
  have he : count V (fun v => !interior V T p v) ≤
      count V q + count V (nextTo V T q) := by
    apply Rat.le_trans (count_mono _) (count_union V q (nextTo V T q))
    intro i _ h
    simpa [interior,q] using h
  exact (show ∀ a b c d : Rat, a ≤ b+c → c ≤ 2*b+d → a ≤ 3*b+d by intros; grind) _ _ _ _ he hh

theorem survives_bound (t : Tree V T) (hn : 2 ≤ V.length) (p : α → Bool) (R : List α) :
    missing V (surviving V T p R) ≤
      3*count V (fun v => !p v) + (leaves V T:Rat) + (R.length:Rat) := by
  have he : count V (fun v => decide (v ∈ R)) ≤ (R.length:Rat) := by
    rw [count_card,Rat.natCast_le_natCast]
    exact length_included (t.unique.sublist List.filter_sublist)
      (fun _ hh => of_decide_eq_true (List.mem_filter.mp hh).2)
  apply Rat.le_trans (count_mono _) (Rat.le_trans (count_union _ _ _)
    (price_add (interior_bound t hn p) he))
  intro v hv h
  simp [surviving,hv] at h ⊢
  grind

theorem PathCover.chain_bound (t : Tree V T) (hn : 2 ≤ V.length) {L : List (List α)}
    (h : PathCover V T U L) : (L.length:Rat) ≤ 2*missing V U + (leaves V T:Rat) :=
  Rat.le_trans (Rat.natCast_le_natCast.mpr h.bound) (start_bound t hn U)
end ConstrainedForest.FG

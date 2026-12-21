import Sectors
/-! How the two end sectors determine the subdivision of a tile. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem toggle {a b : Prop} [Decidable a] [Decidable b] :
    (decide a != decide b) = true ↔ (a ∧ ¬b) ∨ (¬a ∧ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]

namespace Instance.TrailSystem
open Kruskal Piecewise
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n}
    {x : Pin I} {j r : Key I} {p : Trail I} {q : Tile I} {t : Rat} {y : I.Point}

namespace Placed
variable (h : H.Placed d y)
include h
theorem breaks_iff (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hj : j ∈ H.retained d) :
    H.breaksTile d j p q = true ↔
    (H.sector d (q.source p) = some j ∧ H.sector d (q.target p) ≠ some j) ∨
    (H.sector d (q.source p) ≠ some j ∧ H.sector d (q.target p) = some j) := by
  unfold Ne
  rw [h.in_sector hp hq (h.at_source hp hq) hj,h.in_sector hp hq (h.at_target hp hq) hj]
  exact toggle (a:=H.cutoff d j < H.edgePhi d j p q.edge q.cell.x)
    (b:=H.cutoff d j < H.edgePhi d j p q.edge q.cell.y)

theorem no_split_sector (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (he : H.splitter d p q = none) :
    H.sector d (q.source p) = H.sector d (q.target p) := by
  have hu : ∀ j ∈ H.retained d, (H.sector d (q.source p) = some j ↔
      H.sector d (q.target p) = some j) := by
    intro j hj
    have hn := List.find?_eq_none.mp he j hj
    change ¬ H.breaksTile d j p q = true at hn
    rw [h.breaks_iff hp hq hj] at hn
    grind
  cases hs : H.sector d (q.source p) with
  | some j => exact ((hu _ (sector_found hs).1).mp hs).symm
  | none =>
    cases ht : H.sector d (q.target p) with
    | none => rfl
    | some j => exact hs.symm.trans ((hu _ (sector_found ht).1).mpr ht)

theorem split_options (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (he : H.splitter d p q = some j)
    (hx : H.AtPin d q p t x) : H.sector d x = none ∨ H.sector d x = some j := by
  cases ha : H.sector d x with
  | none => exact .inl rfl
  | some r =>
    obtain ⟨hj,hb⟩ := splitter_found he
    have hm := (retained_iff.mp hj).1
    have hr := (retained_iff.mp (sector_found ha).1).1
    exact .inr (congrArg some (h.cover_unique hp hq hr hm
      (h.sector_cover hp hq hx ha) (h.interface_cover hp hm hq hb)))

theorem split_sectors (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (he : H.splitter d p q = some j) :
    (H.sector d (q.source p) = some j ∧ H.sector d (q.target p) = none) ∨
    (H.sector d (q.source p) = none ∧ H.sector d (q.target p) = some j) := by
  obtain ⟨hj,hb⟩ := splitter_found he
  rcases (h.breaks_iff hp hq hj).mp hb with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨ha,(h.split_options hp hq he (h.at_target hp hq)).resolve_right hb⟩
  · exact .inr ⟨(h.split_options hp hq he (h.at_source hp hq)).resolve_right ha,hb⟩

theorem socket_out (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (he : H.splitter d p q = some j) :
    H.sector d (H.socket d j p q) = none := by
  have hm := (retained_iff.mp (splitter_found he).1).1
  have hx := h.at_socket hp hq he
  apply (h.split_options hp hq he hx).resolve_right
  rw [h.in_sector hp hq hx (splitter_found he).1,
    (h.interface_spec hp hm hq (splitter_found he).2).2.2]
  exact Rat.not_lt.mpr Rat.le_refl
end Placed
end Instance.TrailSystem
end ConstrainedForest

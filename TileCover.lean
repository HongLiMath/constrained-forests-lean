import OwnVariation
/-! Cells that can be used by a core at any admissible threshold.
Disjointness is simultaneous over every group and every such threshold. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Piecewise

theorem one_charge {α : Type} {xs : List α} (hn : xs.Nodup) (f : α → Rat)
    {k : Rat} (hk : 0 ≤ k) (hf : ∀ a ∈ xs, f a ≤ k)
    (hu : ∀ a ∈ xs, ∀ b ∈ xs, f a ≠ 0 → f b ≠ 0 → a = b) : rs xs f ≤ k := by
  by_cases he : ∀ a ∈ xs, f a = 0
  · rw [rs_eq_zero he]; exact hk
  · obtain ⟨a,ha,hg⟩ : ∃ a ∈ xs, f a ≠ 0 := by grind
    rw [rs_single hn ha (fun b hb hd => by
      by_cases hh : f b = 0
      · exact hh
      · exact False.elim (hd (hu b hb a ha hh hg)))]
    exact hf _ ha

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def coversTile (p : Trail I) (q : Tile I) (j : Key I) :=
  decide (H.sigma d j ≤ H.edgePhi d j p q.edge q.cell.x ∧
    H.sigma d j ≤ H.edgePhi d j p q.edge q.cell.y)
def foreignLen (p : Trail I) (q : Tile I) (j : Key I) : Rat :=
  if H.own d j p then 0 else if H.coversTile d p q j then q.len else 0
def foreignTotal (p : Trail I) (j : Key I) := rs (H.tiles d p) (fun q => H.foreignLen d p q j)
variable {H d} {p : Trail I} {q : Tile I} {j r : Key I} {y : I.Point}

theorem foreign_active (hl : H.foreignLen d p q j ≠ 0) :
    H.own d j p ≠ true ∧ H.coversTile d p q j = true := by
  unfold foreignLen at hl
  split at hl
  · contradiction
  next he =>
    split at hl
    next ha => exact ⟨he,ha⟩
    contradiction

namespace Placed
variable (h : H.Placed d y)
include h
theorem covers_all (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (hc : H.coversTile d p q j = true) {t : Rat} (ht : On q.cell t) :
    H.sigma d j ≤ H.edgePhi d j p q.edge t := by
  have hh := of_decide_eq_true hc
  rcases (h.tile_linear hp hj hq).between (h.on_first hp hq).2 ht with hu | hu
  · exact Rat.le_trans hh.1 hu.1
  · exact Rat.le_trans hh.2 hu.1

theorem tile_out (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (hc : H.coversTile d p q j ≠ true) :
    ∀ t, On q.cell t → H.edgePhi d j p q.edge t ≤ H.sigma d j := by
  rcases h.tile_side hp hj hq with he|he
  · exact he
  · exact False.elim (hc (decide_eq_true ⟨he _ (h.on_first hp hq),he _ (h.on_last hp hq)⟩))
theorem cover_unique (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hj : j ∈ H.groups d)
    (hr : r ∈ H.groups d) (ha : H.coversTile d p q j = true)
    (hb : H.coversTile d p q r = true) : j = r := by
  obtain ⟨hl,hu⟩ := h.tile_range hp hq (h.on_first hp hq)
  exact h.edge_unique hj hr hp (mem_tiles.mp hq).1 hl hu
    (of_decide_eq_true ha).1 (of_decide_eq_true hb).1

theorem foreign_unique (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (j : Key I)
    (hj : j ∈ H.groups d) (r : Key I) (hr : r ∈ H.groups d)
    (ha : H.foreignLen d p q j ≠ 0) (hb : H.foreignLen d p q r ≠ 0) : j = r :=
  h.cover_unique hp hq hj hr (foreign_active ha).2 (foreign_active hb).2

theorem foreign_nonneg (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (j : Key I) :
    0 ≤ H.foreignLen d p q j ∧ H.foreignLen d p q j ≤ q.len := by
  have hn := h.tile_len hp hq
  unfold foreignLen
  split
  · exact ⟨Rat.le_refl,hn⟩
  · split
    · exact ⟨hn,Rat.le_refl⟩
    · exact ⟨Rat.le_refl,hn⟩

theorem foreign_var (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (ho : H.own d j p ≠ true) : H.varTile d j p q ≤ H.foreignLen d p q j := by
  rw [foreignLen,if_neg ho]
  split
  next _ =>
    have he := (h.tile_info hp hq).2.2.1
    have hm := h.edge_shift hj p q.edge he.order
    rw [← he.size] at hm
    exact variation_le (Rat.le_of_lt (band_range (h.sigma_pos hj)).1) hm.1 hm.2 (h.tile_len hp hq)
  next hf =>
    have he := h.tile_out hp hj hq hf
    unfold varTile
    dsimp only
    rw [variation_inactive (he _ (h.on_first hp hq)) (he _ (h.on_last hp hq))]
    exact Rat.le_refl
end Placed
end Instance.TrailSystem
end ConstrainedForest

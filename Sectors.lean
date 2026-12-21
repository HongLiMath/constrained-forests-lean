import Pins
/-! The region assigned to each junction and the (at most one)
active interface on each tile. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Piecewise
theorem find_unique {α : Type} {xs : List α} {f : α → Bool} {a : α}
    (ha : a ∈ xs) (hf : f a = true) (hu : ∀ b ∈ xs, f b = true → a = b) :
    xs.find? f = some a := by
  cases h : xs.find? f with
  | none => exact False.elim (List.find?_eq_none.mp h _ ha hf)
  | some b => rw [hu _ (List.mem_of_find?_eq_some h) (List.find?_some h)]

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def sector (x : Pin I) := (H.retained d).find? (fun j => decide (H.cutoff d j < x.level H d j))
def splitter (p : Trail I) (q : Tile I) :=
  (H.retained d).find? (fun j => H.breaksTile d j p q)
def socket (j : Key I) (p : Trail I) (q : Tile I) : Pin I := q.mark p (H.interfaceAt d j p q)

variable {H d} {x : Pin I} {j r : Key I} {p : Trail I} {q : Tile I} {t : Rat} {y : I.Point}
theorem sector_found (he : H.sector d x = some j) :
    j ∈ H.retained d ∧ H.cutoff d j < x.level H d j :=
  ⟨List.mem_of_find?_eq_some he,of_decide_eq_true (List.find?_some (p:=fun r => decide (H.cutoff d r < x.level H d r)) he)⟩
theorem sector_out (he : H.sector d x = none) (hj : j ∈ H.retained d) :
    x.level H d j ≤ H.cutoff d j :=
  Rat.not_lt.mp (fun hh => List.find?_eq_none.mp he _ hj (decide_eq_true hh))
theorem splitter_found (he : H.splitter d p q = some j) :
    j ∈ H.retained d ∧ H.breaksTile d j p q = true :=
  ⟨List.mem_of_find?_eq_some he,List.find?_some (p:=fun r => H.breaksTile d r p q) he⟩

namespace Placed
variable (h : H.Placed d y)
include h
theorem terminal_sector {a : I.Vertex} (ha : H.P a = true) : H.sector d (.site a) = none := by
  apply List.find?_eq_none.mpr
  intro j hj he
  have hl := h.cutoff_pos (retained_iff.mp hj).1
  have ht : H.cutoff d j < H.vertexPhi d j a := of_decide_eq_true he
  have ha' : H.vertexPhi d j a ≤ 0 :=
    Rat.le_trans (least_left _ _) (by rw [h.zero_terminal ha]; exact Rat.le_refl)
  exact Rat.not_lt.mpr ha' (lt_lt hl ht)

theorem in_sector (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hx : H.AtPin d q p t x)
    (hj : j ∈ H.retained d) :
    H.sector d x = some j ↔ H.cutoff d j < H.edgePhi d j p q.edge t := by
  have hm := (retained_iff.mp hj).1
  rw [← hx.level _ hm]
  constructor
  · exact fun he => (sector_found he).2
  · intro ht
    apply find_unique hj (decide_eq_true ht)
    intro r hr he
    have ha := (retained_iff.mp hr).1
    have hd : H.cutoff d r < x.level H d r := of_decide_eq_true he
    rw [hx.level _ hm] at ht
    rw [hx.level _ ha] at hd
    exact h.cover_unique hp hq hm ha (h.has_cover hp hm hq hx.onCell (Rat.le_of_lt ht))
      (h.has_cover hp ha hq hx.onCell (Rat.le_of_lt hd))

theorem sector_cover (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hx : H.AtPin d q p t x)
    (he : H.sector d x = some j) : H.coversTile d p q j = true := by
  have hj := (sector_found he).1
  exact h.has_cover hp (retained_iff.mp hj).1 hq hx.onCell
    (Rat.le_of_lt ((h.in_sector hp hq hx hj).mp he))

theorem splitter_iff (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    H.splitter d p q = some j ↔ j ∈ H.retained d ∧ H.breaksTile d j p q = true := by
  refine ⟨splitter_found,?_⟩
  rintro ⟨hj,hb⟩
  have hm := (retained_iff.mp hj).1
  apply find_unique hj hb
  intro r hr he
  have ha := (retained_iff.mp hr).1
  exact h.cover_unique hp hq hm ha (h.interface_cover hp hm hq hb) (h.interface_cover hp ha hq he)

theorem at_socket (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (he : H.splitter d p q = some j) :
    H.AtPin d q p (H.interfaceAt d j p q) (H.socket d j p q) :=
  at_mark p (h.interface_on hp (retained_iff.mp (splitter_found he).1).1 hq (splitter_found he).2)
end Placed
end Instance.TrailSystem
end ConstrainedForest

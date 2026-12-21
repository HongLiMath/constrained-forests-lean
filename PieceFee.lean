import Straight
/-! The cost of an exterior piece is computed from the two depths.
If a retained own core exists, its cutoff caps both of these depths. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal Piecewise
theorem gap_order {x y z : Rat} (h : x ≤ y) (k : y ≤ z) :
    gap x y + gap y z = gap x z := by
  rw [gap,if_pos h,gap,if_pos k,gap,if_pos (Rat.le_trans h k)]
  grind

theorem gap_increment {x y : Rat} {f : Rat → Rat} {u : Rat}
    (hm : ∀ {x y}, x ≤ y → f x ≤ f y)
    (h : ∀ {x y}, x ≤ y → f y - f x ≤ u * (y-x)) :
    gap (f x) (f y) ≤ u * gap x y := by
  by_cases he : x ≤ y
  · rw [gap,if_pos (hm he),gap,if_pos he]; exact h he
  · have hf := Rat.le_of_lt (Rat.not_le.mp he)
    rw [gap_comm,gap_comm x,gap,if_pos (hm hf),gap,if_pos hf]; exact h hf

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def vary (F : Rat → Rat) (s : LineSeg I) :=
  gap (F (H.radius d s.x)) (F (H.radius d s.y))
def pieceFee (s : LineSeg I) := H.vary d (primitive (H.prices d)) s
def armFee (j : Key I) (s : LineSeg I) :=
  H.vary d (cappedPrice (H.prices d) (H.cutoff d j)) s
def due (a : Fragment I) := if a.side = none then H.pieceFee d a.seg else 0
def outerDue (p : Trail I) := rs (H.fragments d p) (H.due d)

variable {H d} {s : LineSeg I} {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point}
    {x : Pin I} {t : Rat} {a : Fragment I}
theorem Straight.price (h : H.Straight d s) : H.pieceFee d s ≤ densityCap*s.len := by
  have he := grid_prices H d
  rw [pieceFee,vary,← h.exactLen]
  exact gap_increment (fun hh => he.monotone hh) (fun hh => (he.step hh).2)

namespace Placed
variable (h : H.Placed d y)
include h
theorem outside_low (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hj : j ∈ H.retained d)
    (ho : H.own d j p = true) (hx : H.AtPin d q p t x) (he : H.sector d x = none) :
    H.radius d x ≤ H.cutoff d j := by
  have hm := (retained_iff.mp hj).1
  have hl := sector_out he hj
  rw [hx.level j hm,edgePhi,own_phi ho] at hl
  rw [h.pin_radius hx]
  exact (show ∀ a b z : Rat, least a b ≤ z → z < b → a ≤ z by
    intro a b z hf; unfold least at hf; split at hf <;> grind) _ _ _ hl
      (lt_lt (h.cutoff_regular hm).hi (band_range (h.sigma_pos hm)).2)

theorem exterior_arm (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hj : j ∈ H.groups d)
    (hg : H.green d j p = true) (ha : H.CorrectPiece d p q a) :
    H.due d a ≤ H.armFee d j a.seg := by
  rw [due]; split
  next he =>
    obtain ⟨_,_,hl,hr,_⟩ := ha.interval
    obtain ⟨ht,ho,_⟩ := green_iff.mp hg
    have hm := retained_iff.mpr ⟨hj,ht⟩
    have hx := h.outside_low hp hq hm ho hl (ha.outer he).1
    have hy := h.outside_low hp hq hm ho hr (ha.outer he).2
    unfold armFee pieceFee vary cappedPrice
    rw [least,if_pos hx,least,if_pos hy]
    exact Rat.le_refl
  · exact gap_nonneg _ _

theorem between_heights (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (ht : On q.cell t) :
    let f := q.height H.P d
    (f q.cell.x ≤ f t ∧ f t ≤ f q.cell.y) ∨ (f q.cell.y ≤ f t ∧ f t ≤ f q.cell.x) := by
  dsimp only
  have hl := ht.1
  have hr := ht.2
  rcases h.tile_peak hp hq with hx|hx <;>
    rw [hx _ ht,hx _ (h.on_first hp hq),hx _ (h.on_last hp hq)] <;> grind

theorem pieces_vary (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)
    (F : Rat → Rat) (hm : ∀ {x y}, x ≤ y → F x ≤ F y) :
    rs (H.pieces d p q) (fun a => H.vary d F a.seg) =
      gap (F (q.h₁ H.P d)) (F (q.h₂ H.P d)) := by
  have hl := h.pin_radius (h.at_source hp hq)
  have hr := h.pin_radius (h.at_target hp hq)
  rw [pieces]
  split
  · simp only [rs_cons,rs_nil,Rat.add_zero,vary,Tile.whole,hl,hr]; rfl
  next j he =>
    have ht := h.at_socket hp hq he
    have hv := h.pin_radius ht
    unfold socket at hv
    simp only [rs_cons,rs_nil,Rat.add_zero,vary,Tile.headSeg,Tile.tailSeg,hl,hr,hv,Tile.h₁,Tile.h₂]
    rcases h.between_heights hp hq ht.onCell with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact gap_order (hm ha) (hm hb)
    · rw [Rat.add_comm,gap_comm,gap_comm (F (q.height H.P d q.cell.x)),
        gap_comm (F (q.height H.P d q.cell.x))]
      exact gap_order (hm ha) (hm hb)
end Placed
end Instance.TrailSystem
end ConstrainedForest

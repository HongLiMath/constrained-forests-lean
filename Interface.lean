import WasteScale
/-! The computed location of each interface is the unique point
of its tile at the chosen level. Threshold endpoints are excluded. -/
set_option autoImplicit false
namespace ConstrainedForest
open Piecewise Kruskal

theorem strict_end {x s : Rat} (hx : s ≠ x) (hs : x ≤ s) : x < s :=
  Rat.not_le.mp (fun he => hx (Rat.le_antisymm he hs))
theorem strict_start {x s : Rat} (hx : s ≠ x) (hs : s ≤ x) : s < x :=
  Rat.not_le.mp (fun he => hx (Rat.le_antisymm hs he))

theorem over_iff {x y s : Rat} (hx : s ≠ x) (hy : s ≠ y) :
    over x y s = true ↔ Straddles x y s := by
  have hn : ∀ z : Rat, s ≠ z → (s < z ∧ ¬z < s) ∨ (z < s ∧ ¬s < z) := by
    intro z he
    by_cases ht : s < z
    · exact .inl ⟨ht,Rat.not_lt.mpr (Rat.le_of_lt ht)⟩
    exact .inr ⟨strict_end he (Rat.not_lt.mp ht),ht⟩
  rcases hn x hx with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hn y hy with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
    simp [over,Straddles,h1,h2,h3,h4]

theorem Piecewise.Linear.hit_iff {i : Leg Rat} {f : Rat → Rat} {s t : Rat}
    (h : Linear i f) (hi : i.x ≤ i.y) (hx : s ≠ f i.x) (hy : s ≠ f i.y)
    (ht : On i t) :
    f t = s ↔ over (f i.x) (f i.y) s = true ∧ t = point i f s := by
  rw [over_iff hx hy]
  constructor
  · intro he
    have hm : Straddles (f i.x) (f i.y) s := by
      have hn := h.between hi ht
      rw [he] at hn
      exact hn.elim (fun hu => .inl ⟨strict_end hx hu.1,strict_start hy hu.2⟩)
        (fun hu => .inr ⟨strict_end hy hu.1,strict_start hx hu.2⟩)
    exact ⟨hm,h.unique hi hm ht he⟩
  · rintro ⟨hm,rfl⟩; exact (h.solve hi hm).2.2

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def breaksTile (j : Key I) (p : Trail I) (q : Tile I) :=
  H.crossing d j p (H.cutoff d j) q
def interfaceAt (j : Key I) (p : Trail I) (q : Tile I) :=
  point q.cell (H.edgePhi d j p q.edge) (H.cutoff d j)
def beforeAt (j : Key I) (p : Trail I) (q : Tile I) :=
  q.offset+H.interfaceAt d j p q
def atInterface (j : Key I) (p : Trail I) (q : Tile I) :=
  q.profile d (H.interfaceAt d j p q)
def contacts (j : Key I) (p : Trail I) (q : Tile I) := H.ports d j (H.atInterface d j p q)
def portFee (j : Key I) (p : Trail I) (q : Tile I) :=
  let k := H.contacts d j p q
  H.atInterface d j p q k.1 + H.atInterface d j p q k.2

variable {H d} {p : Trail I} {q : Tile I} {j r : Key I} {y : I.Point} {t : Rat}
namespace Placed
variable (h : H.Placed d y)
include h
theorem hit_iff (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p) (ht : On q.cell t) :
    H.edgePhi d j p q.edge t = H.cutoff d j ↔
    H.breaksTile d j p q = true ∧ t = H.interfaceAt d j p q := by
  have he := (h.cutoff_regular hj).ends hp hq
  exact (h.tile_linear hp hj hq).hit_iff (h.on_first hp hq).2 he.1 he.2 ht

theorem interface_spec (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (hb : H.breaksTile d j p q = true) :
    let t := H.interfaceAt d j p q
    q.cell.x < t ∧ t < q.cell.y ∧ H.edgePhi d j p q.edge t = H.cutoff d j := by
  have he := (h.cutoff_regular hj).ends hp hq
  exact (h.tile_linear hp hj hq).solve (h.on_first hp hq).2 ((over_iff he.1 he.2).mp hb)

theorem interface_on (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (hb : H.breaksTile d j p q = true) : On q.cell (H.interfaceAt d j p q) :=
  let hs := h.interface_spec hp hj hq hb
  ⟨Rat.le_of_lt hs.1,Rat.le_of_lt hs.2.1⟩

theorem has_cover (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (ht : On q.cell t) (hf : H.cutoff d j ≤ H.edgePhi d j p q.edge t) :
    H.coversTile d p q j = true := by
  apply Classical.byContradiction
  intro he
  exact Rat.not_lt.mpr (Rat.le_trans hf (h.tile_out hp hj hq he _ ht)) (h.cutoff_regular hj).lo

theorem interface_cover (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (hb : H.breaksTile d j p q = true) : H.coversTile d p q j = true := by
  apply h.has_cover hp hj hq (h.interface_on hp hj hq hb)
  rw [(h.interface_spec hp hj hq hb).2.2]; exact Rat.le_refl

theorem contacts_spec (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (hb : H.breaksTile d j p q = true) :
    let k := H.contacts d j p q
    let f := H.atInterface d j p q
    k ∈ H.starts d ∧ H.identified d k j ∧ f k.1 ≤ 2*H.groupPrice d j ∧ f k.2 ≤ 2*H.groupPrice d j := by
  have ht := h.interface_on hp hj hq hb
  obtain ⟨ha,hu⟩ := h.tile_range hp hq ht
  exact h.edge_ports hj hp (mem_tiles.mp hq).1 ha hu
    (h.covers_all hp hj hq (h.interface_cover hp hj hq hb) ht)

theorem port_fee (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hq : q ∈ H.tiles d p)
    (hb : H.breaksTile d j p q = true) : H.portFee d j p q ≤ 4*H.groupPrice d j := by
  have hh := (h.contacts_spec hp hj hq hb).2.2
  exact Rat.le_trans (price_add hh.1 hh.2)
    ((show ∀ x : Rat, 2*x+2*x ≤ 4*x by intros; grind) _)
end Placed
end Instance.TrailSystem
end ConstrainedForest

import Directed
/-! The far endpoint of an oriented path is separated in the fine
ultrametric. The loss bound is uniform in the chosen direction. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata

theorem green_loss_calc {p r a g c t z : Rat} (hg : 0 < g) (ha : g ≤ a)
    (hp : 0 < p) (hr : p ≤ r) (hc : c-p ≤ g*p)
    (ht : r-5*a*r ≤ t) (he : z=c-t+0) :
    c ≤ (1+g)*r ∧ z ≤ 6*a*r := by
  have := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hp)
  have := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_trans (Rat.le_of_lt hg) ha)
  have := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt hg)
  grind

namespace Instance.TrailSystem.Placed
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {j k : Key I} {b : Bool} {x z : I.Vertex} (h : H.Placed d y)
include h
theorem side_zero (hx : H.fineSide d j b x = true) : H.sideDist d j b (.site x) = 0 := by
  have ha := H.side_sub d j b _ hx
  have he := depth_le (d x) hx
  rw [h.terminal_metric.diag _ ha] at he
  apply Rat.le_antisymm he
  obtain ⟨a,ha',he',_⟩ := nearest (P:=H.fineSide d j b) ⟨x,hx⟩ (d x)
  rw [he']
  exact h.nonneg _ _ ha (H.side_sub d j b _ ha')

variable (hj : j ∈ H.groups d)
include hj
theorem side_lower (hz : H.fineSide d j (!b) z = true) :
    H.groupPrice d j - 5*H.alpha d (H.groupPrice d j)*H.groupPrice d j ≤
    H.sideDist d j b (.site z) := by
  obtain ⟨x,hx,he,_⟩ := nearest (h.side_live hj b) (d z)
  change _ ≤ depth (H.fineSide d j b) (d z)
  rw [he,h.terminal_metric.symm (H.side_sub d j _ _ hz) (H.side_sub d j _ _ hx)]
  exact h.across_sides hj hx hz

variable (hp : p ∈ H.G) (hg : H.green d j p = true)
include hp hg
theorem arrow_ends (hk : label (I:=I) p = some k) (b : Bool) :
    let a := anchor k (H.flipKey d j b k)
    let c := anchor k (!(H.flipKey d j b k))
    H.fineSide d j b a = true ∧ H.fineSide d j (!b) c = true ∧
    Walk (H.Fair d) (.site a) (H.arrows d j b p) (.site c) := by
  obtain ⟨l,hl,hl'⟩ := own_key hp (green_iff.mp hg).2.1
  have := Option.some.inj (hl'.symm.trans hk)
  subst l
  have ht := mem_cluster.mp hl
  have he := h.orient_key hj ht.1 ht.2 b
  exact ⟨he.1,he.2,by rw [arrows,if_pos hg]; exact h.orient_walk hp hk j b⟩

theorem arrow_bounds (b : Bool) :
    H.pathCost p ≤ (1+gammaCF)*H.groupPrice d j ∧
    H.arcBill d j b p ≤ 6*H.alpha d (H.groupPrice d j)*H.groupPrice d j := by
  have ho := (green_iff.mp hg).2.1
  obtain ⟨k,_,hk⟩ := own_key hp ho
  obtain ⟨ha,hb,hw⟩ := h.arrow_ends hj hp hg hk b
  have hh := hw.loss (H.sideDist d j b)
  have hl : span (H.arrows d j b p) = H.pathCost p := by
    rw [arrows,if_pos hg,h.orient_length hp]
  rw [hl,h.side_zero ha] at hh
  have hc := of_decide_eq_true (own_iff.mp ho).1
  exact green_loss_calc gamma_pos (H.alpha_range d _).1 hc.1
    (h.own_bounds hp hj ho).2.1 hc.2 (h.side_lower hj hb) hh

theorem arrow_small (b : Bool) : H.arcBill d j b p ≤ 12*lambdaC*H.pathCost p := by
  have hs : H.alpha d (H.groupPrice d j) ≤ lambdaC := Rat.le_trans (H.alpha_range d _).2
    (hp_anti (by decide +kernel : L₂/2 ≤ L₂))
  have hw := (h.own_bounds hp hj (green_iff.mp hg).2.1).2.2.1
  exact (show ∀ z a r u x c : Rat, z ≤ 6*a*r → a ≤ u → 0 < u → 0 < r →
    r ≤ 2*x → x ≤ c → z ≤ 12*u*c by
    intro z a r u x c _ ha hu hr hw hx
    have := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hr)
    have := Rat.mul_le_mul_of_nonneg_left hw (Rat.le_of_lt hu)
    have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt hu)
    grind) _ _ _ _ _ _ (h.arrow_bounds hj hp hg b).2 hs lC_pos (h.price_pos hj) hw (h.each p hp).2
end Instance.TrailSystem.Placed
end ConstrainedForest

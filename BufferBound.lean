import Schedule
/-! Control on the total buffer price, in binary merge units.
A node with k children accounts for k-1 such units. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding
theorem rounded_size {l g y W L j pre z : Rat} (hy : 0 < y) (hle : y ≤ W)
    (hs : 11000*l ≤ 1) (hg : 11000*g ≤ 1) (hL : L-W ≤ l*y)
    (hp : 0 ≤ pre) (hk : pre ≤ L-j) (hj : 0 ≤ j) (hz : z ≤ (1+5*g)*j) :
    z ≤ 3*W := by
  have := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt hy)
  have := Rat.mul_le_mul_of_nonneg_right hg hj
  grind

theorem phase_bound_calc {l k a b z W : Rat} (hl : 0 < l) (hk : 0 < k)
    (he : k*a = 1) (hb : 0 ≤ b) (hW : 0 < W) (hz : z ≤ 3*W)
    (h : (l*(10*k)+4*l)*b ≤ z*(4*l)) :
    4*b ≤ 10*a*W := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hz (Rat.le_of_lt (Rat.mul_pos (by decide +kernel : (0:Rat) < 4) hl))
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hl) hb
  have h3 : 10*k*b ≤ 12*W := by
    apply Rat.le_of_mul_le_mul_left _ hl
    grind
  apply Rat.le_of_mul_le_mul_left _ hk
  rw [← Rat.mul_assoc k,Rat.mul_comm (10:Rat) a,← Rat.mul_assoc k,← Rat.mul_assoc k a,he]
  grind

theorem buffer_bound {xs : List Rat} (hx : ∀ p ∈ xs, 0 ≤ p) {W : Rat}
    (hw : 0 < W) (hs : rs xs id ≤ 3*W) :
    let q := optPhase (L₂*T₂) origin xs
    4*bufferCost (L₂*T₂) xs q ≤ 10*μ*W := by
  have hh := phase_average (u:=L₂*T₂) (w:=4*L₂) (z:=origin) rfl hx
  unfold T₂ at hh
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at hh
  have hb : 0 ≤ bufferCost (L₂*T₂) xs (optPhase (L₂*T₂) origin xs) :=
    rs_nonneg (fun p hp => Rat.mul_nonneg (hx p hp) (ind_nonneg _))
  exact phase_bound_calc (Rat.natCast_pos.mpr L_pos) (Rat.natCast_pos.mpr K_pos)
    mu_spec.2 hb hw hs hh

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def microFees := (fees H.P d).map (H.microPrice d)
def phase := optPhase (L₂*T₂) origin (H.microFees d)
def rounded (p : Rat) := coarse (H.phase d) (H.microPrice d p)
def inBuffer (p : Rat) := buffer (H.phase d) (decade (H.microPrice d p))

theorem micro_list_nn (hn : Nonneg H.P d) : ∀ x ∈ H.microFees d, 0 ≤ x := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have h0 := fees_nonneg hn p hp
  exact Rat.le_trans h0 (H.micro_up d h0).1

theorem micro_total (hn : Nonneg H.P d) :
    rs (H.microFees d) id ≤ (1+5*gammaCF)*mst H.P d := by
  rw [microFees,rs_map,← fee_total,← rs_smul]
  exact rs_mono (fun p hp => (H.micro_up d (fees_nonneg hn p hp)).2)

theorem coarse_twice (q : Phase) {p : Rat} (hp : 0 ≤ p) : coarse q p ≤ 2*p := by
  by_cases hz : p = 0
  · rw [hz,coarse_zero,Rat.mul_zero]; exact Rat.le_refl
  · have hh := Rat.not_le.mp (fun he => hz (Rat.le_antisymm he hp))
    exact Rat.le_trans (coarse_bound q hh).2.2 (Rat.mul_le_mul_of_nonneg_left
      (decade_bounds hh).1 (by decide +kernel))

theorem buffered_merges (hn : Nonneg H.P d) {W : Rat} (hw : 0 < W)
    (hs : rs (H.microFees d) id ≤ 3*W) :
    2*rs (run H.P d) (fun q => H.rounded d q.p * ind (H.inBuffer d q.p)) ≤ 10*μ*W := by
  have hb := buffer_bound (H.micro_list_nn d hn) hw hs
  dsimp only at hb
  apply Rat.le_trans _ hb
  unfold bufferCost microFees fees
  rw [rs_map,rs_map,← rs_smul,← rs_smul]
  apply rs_mono
  intro q hq
  have h0 := fee_nonneg hn _ hq
  have h1 := coarse_twice (H.phase d) (Rat.le_trans h0 (H.micro_up d h0).1)
  have hh : ∀ x y z : Rat, x ≤ 2*y → 0 ≤ z → 2*(x*z) ≤ 4*(y*z) := by
    intro x y z he hz
    have := Rat.mul_le_mul_of_nonneg_right he hz
    grind
  exact hh _ _ _ h1 (ind_nonneg (H.inBuffer d q.p))
end Instance.TrailSystem

namespace Instance.Site.Focus
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : Off.SplitOne}
theorem buffers (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader s) (hi : w.Listed v b) :
    let H := w.trails v cut s
    let d := w.nowD v
    2*rs (run H.P d) (fun q => H.rounded d q.p * ind (H.inBuffer d q.p)) ≤ 10*μ*w.W v cut := by
  let H := w.trails v cut s
  have ht := h.before hm hs (hi _ ((w.space v).final_spec h.space_ok).2.2.1)
  have hp := h.post_bounds hm hs hi
  exact H.buffered_merges _ h.post_nn hp.posW
    (rounded_size h.growth ht.smaller lambda_small gamma_small ht.close hp.nonneg hp.paid
      (Rat.le_of_lt hp.posL) (H.micro_total _ h.post_nn))
end Instance.Site.Focus
end ConstrainedForest

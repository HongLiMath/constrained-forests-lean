import DisjointBands
/-! Classification by excess length. Excluded paths still remain in
the counting graph, and are charged at their full physical length. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
theorem aside_one {g p c : Rat} (ht : 11000*g ≤ 1) (hp : 0 ≤ p)
    (hc : p ≤ c) (h : ¬ (0 < p ∧ c-p ≤ g*p)) : g*c ≤ 2*(c-p) := by
  have he := Rat.mul_le_mul_of_nonneg_right (show g ≤ 1 by grind) (show 0 ≤ c-p by grind)
  by_cases h0 : 0 < p
  · have hk : ¬c-p ≤ g*p := fun hh => h ⟨h0,hh⟩
    grind
  · have hz := Rat.le_antisymm (Rat.not_lt.mp h0) hp
    subst p
    grind

theorem small_factor {g D W : Rat} (h : D ≤ g^90*W) :
    2*D ≤ g*(2*g^89*W) := by
  rw [Rat.pow_succ] at h
  grind

namespace Instance.TrailSystem
abbrev Trail (I : Instance) := Off.Wire I.n I.m
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def pathCost (p : Trail I) := Off.Wire.value (I.paid H.K) p
def keyPrice (p : Trail I) := Off.Wire.levelPrice H.P d p
def candidate (p : Trail I) :=
  decide (0 < H.keyPrice d p ∧ H.excessLength d p ≤ gammaCF*H.keyPrice d p)
def asideCost := I.copySize * rs H.G (fun p => if H.candidate d p then 0 else H.pathCost p)

structure Priced : Prop extends H.Protected where
  nonneg : Nonneg H.P d
  each : ∀ p ∈ H.G, 0 ≤ H.keyPrice d p ∧ H.keyPrice d p ≤ H.pathCost p

namespace Priced
variable {H : I.TrailSystem} {d : Table I.n} (h : H.Priced d)
include h
theorem paid : H.endLoss d ≤ H.Dstar d :=
  (H.paid_bounds h.toProtected h.nonneg (fun p hp => (h.each p hp).2)).2.2.1
theorem excess_pos {p : Trail I} (hp : p ∈ H.G) : 0 ≤ H.excessLength d p :=
  (show ∀ a b : Rat, a ≤ b → 0 ≤ b-a by intros; grind) _ _ (h.each p hp).2

theorem aside_bound : gammaCF*H.asideCost d ≤ 2*H.Dstar d := by
  have he : gammaCF*rs H.G (fun p => if H.candidate d p then 0 else H.pathCost p) ≤
      2*rs H.G (H.excessLength d) := by
    rw [← rs_smul,← rs_smul]
    apply rs_mono
    intro p hp
    split
    · rw [Rat.mul_zero]
      exact Rat.mul_nonneg (by decide +kernel) (h.excess_pos hp)
    next hn =>
      exact aside_one gamma_small (h.each _ hp).1 (h.each _ hp).2
        (fun hh => hn (decide_eq_true hh))
  have aux : ∀ g x a b k : Rat, 0 ≤ x → g*a ≤ 2*b → x*b ≤ k → g*(x*a) ≤ 2*k := by
    intro g x a b k hx he _
    have := Rat.mul_le_mul_of_nonneg_left he hx
    grind
  exact aux _ _ _ _ _ (Rat.le_of_lt I.copy_pos) he h.paid

theorem aside_small (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    H.asideCost d ≤ 2*gammaCF^89*H.massCost :=
  Rat.le_of_mul_le_mul_left (Rat.le_trans h.aside_bound (small_factor hb)) gamma_pos

theorem endpoints {p : Trail I} (hp : p ∈ H.G) (hf : 0 < H.keyPrice d p) :
    ∃ a b, p.src = some a ∧ p.dst = some b ∧ H.P a = true ∧ H.P b = true ∧ a ≠ b := by
  unfold keyPrice Off.Wire.levelPrice at hf
  cases ha : p.src <;> cases hb : p.dst <;> rw [ha,hb] at hf
  · exact False.elim (Rat.not_lt.mpr Rat.le_refl hf)
  · exact False.elim (Rat.not_lt.mpr Rat.le_refl hf)
  · exact False.elim (Rat.not_lt.mpr Rat.le_refl hf)
  · rename_i a b
    have hn : a ≠ b := by
      intro he
      subst b
      simp only [bott_self] at hf
      exact Rat.not_lt.mpr Rat.le_refl hf
    have he := h.complete _ hp (by simp [ha,hb,hn])
    rw [ha,hb] at he
    exact ⟨a,b,rfl,rfl,he.1,he.2,hn⟩
end Priced
end Instance.TrailSystem
namespace Instance.Site.Focus
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : Off.SplitOne}
    (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader s)
include h hm hs
theorem priced : (w.trails v cut s).Priced (w.nowD v) :=
  ⟨h.protected_trails hm hs,h.post_nn,fun _ hp => h.path_bounds hm hs h.post_paid.valid hp⟩

theorem Dstar_bound (hi : w.Listed v b) :
    let H := w.trails v cut s
    H.Dstar (w.nowD v) ≤ gammaCF^90*H.massCost := by
  dsimp only
  rw [h.trails_cost hs cut]
  have hp := h.post_bounds hm hs hi
  have aux : ∀ D C p a g t x : Rat, 0 ≤ C → 0 ≤ p → 0 ≤ a → 0 ≤ g → 0 ≤ t →
      D+C+p+a+g+t ≤ x → D ≤ x := by intros; grind
  exact aux _ _ _ _ _ _ _ hp.nonneg (root_bounds h.post_nn).1 (gap_nonneg _ _) (gap_nonneg _ _)
    (h.toGood.time_part_nonneg v) hp.small
end Instance.Site.Focus
end ConstrainedForest

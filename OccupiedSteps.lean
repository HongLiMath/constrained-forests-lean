import PremiumGap
/-! Charge distinct occupied coarse levels, in increasing order,
to disjoint microprice intervals. In particular the factor in this
charge is independent of the number of levels in a dyadic interval. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding
theorem shorter_round {p r a : Rat} (hr : 0 < r) (ha : a ≤ halfPow 2)
    (he : p ≤ (1+2*a)*r) : 2*p ≤ 3*r := by
  have h1 : 4*a ≤ 1 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left ha (by decide +kernel)) (by decide +kernel)
  have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hr)
  grind

theorem step_cost {g r p x y : Rat} (hg : 0 < g) (hp : 2*p ≤ 3*r)
    (he : g*r ≤ 2*(y-x)) : g*(2*p) ≤ 6*(y-x) := by
  have := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt hg)
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) {x y p : Rat}

theorem reached (hp : p ∈ H.prices d) (hy : 0 ≤ y) (he : p ≤ H.rounded d y) :
    ∃ r, 0 < r ∧ r ≤ y ∧ H.rounded d r = p := by
  obtain ⟨a,b,_,_,hr,ht⟩ := price_iff.mp hp
  by_cases hz : bott H.P d a b ≤ y
  · exact ⟨_,hr,hz,ht⟩
  · have hm := H.coarse_order' d _ _ hy (Rat.le_of_lt (Rat.not_le.mp hz))
    rw [ht] at hm
    have hh := Rat.le_antisymm hm he
    have hpos := (H.grid_prices d).price _ hp |>.pos
    refine ⟨y,Rat.not_le.mp ?_,Rat.le_refl,hh⟩
    intro hy'
    rw [Rat.le_antisymm hy' hy,H.coarse_zero'] at hh
    exact Rat.not_le.mpr hpos (by rw [← hh]; exact Rat.le_refl)

theorem step_interval (hx : 0 ≤ x) (hy : 0 < y) (he : H.rounded d x < H.rounded d y) :
    x ≤ y ∧ gammaCF*(2*H.rounded d y) ≤ 6*(H.microPrice d y-H.microPrice d x) := by
  have hxy := Rat.le_of_lt (Rat.not_le.mp (fun hz =>
    Rat.not_lt.mpr (H.coarse_order' d _ _ (Rat.le_of_lt hy) hz) he))
  have hj : H.microPrice d x < H.microPrice d y := by
    apply Rat.not_le.mp
    intro hm
    have ht := Rat.le_antisymm (H.micro_order d _ _ hx hxy) hm
    unfold rounded at he
    rw [ht] at he
    exact Rat.not_lt.mpr Rat.le_refl he
  have ha := hp_anti (Nat.le_trans (by decide +kernel : 2 ≤ L₂/2) (H.exponent_range d y).1)
  exact ⟨hxy,step_cost gamma_pos (shorter_round hy ha (H.rounded_bound d hy).2)
    (H.leap d hx hxy hj)⟩

theorem occupied_bound {xs : List Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (hd : xs.Nodup)
    (hs : ∀ p ∈ xs, p ∈ H.prices d ∧ H.rounded d x < p ∧ p ≤ H.rounded d y) :
    gammaCF * rs xs (fun p => 2*p) ≤ 6*(H.microPrice d y - H.microPrice d x) := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs x with
  | ind n ih =>
    by_cases hz : xs = []
    · subst xs
      rw [rs_nil,Rat.mul_zero]
      exact (show ∀ a b : Rat, a ≤ b → 0 ≤ 6*(b-a) by intros; grind)
        _ _ (H.micro_order d _ _ hx hxy)
    obtain ⟨p,hp⟩ := argmin_exists (w:=id) (List.exists_mem_of_ne_nil xs hz)
    obtain ⟨hm,hmin⟩ := argmin_spec hp
    obtain ⟨h1,h2,h3⟩ := hs p hm
    obtain ⟨r,hr,hry,hpr⟩ := H.reached d h1 (Rat.le_trans hx hxy) h3
    rw [← hpr] at h2
    have hw := (H.step_interval d hx hr h2).2
    rw [hpr] at hw
    let f := fun a => decide (a=p)
    let ys := xs.filter (fun a => !f a)
    have hl : ys.length < n := hn ▸ filter_drops (p:=f) hm (decide_eq_true rfl)
    have hs' : ∀ a ∈ ys, a ∈ H.prices d ∧ H.rounded d r < a ∧ a ≤ H.rounded d y := by
      intro a ha
      obtain ⟨ht,he⟩ := List.mem_filter.mp ha
      have hne : a ≠ p := by simpa [f] using he
      rw [hpr]
      exact ⟨(hs a ht).1,Rat.not_le.mp (fun he => hne (Rat.le_antisymm he (hmin _ ht))),
        (hs _ ht).2.2⟩
    have hnext := ih _ hl (Rat.le_of_lt hr) hry (hd.filter _) hs' rfl
    have he : rs (xs.filter f) (fun p => 2*p) = 2*p := by
      rw [rs_filter,rs_single hd hm]
      · simp [f]
      · intro a _ ha; simp [f,ha]
    rw [rs_parts xs f,he]
    exact (show ∀ g p z x y r : Rat, g*(2*p) ≤ 6*(r-x) → g*z ≤ 6*(y-r) →
      g*(2*p+z) ≤ 6*(y-x) by intros; grind) _ _ _ _ _ _ hw hnext
end Instance.TrailSystem
end ConstrainedForest

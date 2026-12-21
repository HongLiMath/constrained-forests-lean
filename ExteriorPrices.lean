import SmallRadius
/-! Materialize the positive, distinct coarse levels, and evaluate
the primitive of the density at the threshold of each path group. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal

theorem small_height {j : Int} {s : Nat} {t p : Rat}
    (hp : p < 2*twoZ j) (ht : t < topBand (4096*halfPow s * p)) :
    t ≤ twoZ (j+14-(s:Int)) := by
  rw [Int.sub_eq_add_neg,twoZ_add,twoZ_add,twoZ_half,show twoZ 14 = 16384 by decide +kernel]
  have aux : ∀ t b r p : Rat, 0 < b → 0 < r → p < 2*b → t < topBand (4096*r*p) →
      t ≤ b*16384*r := by
    intro t b r p hb hr hp ht
    have := (band_arith (4096*r*p)).2
    have := Rat.mul_lt_mul_of_pos_left hp hr
    have := Rat.mul_pos hb hr
    grind
  exact aux _ _ _ _ (twoZ_pos j) (hp_pos s) hp ht

theorem buffer_height {t p a z : Rat} (hz : 0 < z) (hp : p ≤ 2*a)
    (ha : 0 ≤ a) (ht : t < topBand (z*p)) : t ≤ 4*z*a := by
  have := (band_arith (z*p)).2
  have := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt hz)
  have := Rat.mul_nonneg (Rat.le_of_lt hz) ha
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def levelKeys := (allPairs I.n).filter (fun k =>
  H.P k.1 && H.P k.2 && decide (0 < H.fee d k))
def prices := reps Eq ((H.levelKeys d).map (fun k => H.rounded d (H.fee d k)))

variable {H d} {p : Trail I} {j : Key I}
theorem price_iff {r : Rat} :
    r ∈ H.prices d ↔ ∃ a b, H.P a = true ∧ H.P b = true ∧ 0 < bott H.P d a b ∧
      H.rounded d (bott H.P d a b) = r := by
  constructor
  · intro hr
    obtain ⟨⟨a,b⟩,hk,he⟩ := List.mem_map.mp (reps_sub Eq _ r hr)
    obtain ⟨⟨ha,hb⟩,hp⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hk).2
      |>.imp_left Bool.and_eq_true_iff.mp
    exact ⟨a,b,ha,hb,of_decide_eq_true hp,he⟩
  · rintro ⟨a,b,ha,hb,hp,rfl⟩
    have hk : (a,b) ∈ H.levelKeys d :=
      List.mem_filter.mpr ⟨by simp [allPairs,mem_all],by simp [ha,hb,fee]; simpa only [bott_eq] using hp⟩
    have hq : H.rounded d (bott H.P d a b) ∈ (H.levelKeys d).map
        (fun k => H.rounded d (H.fee d k)) := List.mem_map.mpr ⟨_,hk,rfl⟩
    obtain ⟨r,hr,he⟩ := reps_cover Eq _ hq rfl
    rw [he]; exact hr

theorem grid_prices (H : I.TrailSystem) (d : Table I.n) :
    GridPrices (H.phase d) (H.prices d) := by
  refine ⟨reps_nodup Eq _ (fun _ _ => rfl),?_⟩
  intro r hr
  obtain ⟨a,b,_,_,hp,rfl⟩ := price_iff.mp hr
  exact ⟨_,_,H.micro_positive d hp,rfl,rfl⟩

theorem micro_twice (H : I.TrailSystem) (d : Table I.n) {r : Rat} (hr : 0 ≤ r) :
    H.microPrice d r ≤ 2*r := by
  have aux : ∀ x y g : Rat, 0 ≤ x → 11000*g ≤ 1 → y ≤ (1+5*g)*x → y ≤ 2*x := by
    intro x y g h e _
    have := Rat.mul_le_mul_of_nonneg_right e h
    grind
  exact aux _ _ _ hr gamma_small (H.micro_up d hr).2

namespace Priced
variable (h : H.Priced d)
include h
theorem cutoff_pos (hj : j ∈ H.groups d) : 0 < H.cutoff d j :=
  lt_lt (h.sigma_pos hj) (h.cutoff_regular hj).lo

end Priced
namespace Placed
variable {y : I.Point} (h : H.Placed d y)
include h
theorem end_price (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true) :
    primitive (H.prices d) (H.cutoff d j) ≤ endFactor * H.keyPrice d p := by
  have hn := Rat.le_of_lt (of_decide_eq_true (own_iff.mp ho).1).1
  have hP := h.price_pos hj
  have he := (h.own_bounds hp hj ho).2.2.1
  have ht := (h.cutoff_regular hj).hi
  unfold sigma scale theta at ht
  cases hb : H.inBuffer d (H.groupPrice d j) with
  | true =>
    rw [if_pos hb] at ht
    exact (grid_prices H d).small_buffer (Rat.le_of_lt (h.cutoff_pos hj)) hn
      (buffer_height (hp_pos _) he hn ht)
  | false =>
    rw [if_neg (by rw [hb]; decide)] at ht
    have hm := H.micro_up d (Rat.le_of_lt hP)
    obtain ⟨hl,hu⟩ := decade_bounds (H.micro_positive d hP)
    apply (grid_prices H d).small_regular (j:=decade (H.microPrice d (H.groupPrice d j))) hb
    · exact small_height (le_lt hm.1 hu) ht
    · apply Rat.le_trans hl
      apply Rat.le_trans (H.micro_twice d (Rat.le_of_lt hP))
      exact (show ∀ x y : Rat, x ≤ 2*y → 2*x ≤ 4*y by intros; grind) _ _ he
end Placed
end Instance.TrailSystem
end ConstrainedForest

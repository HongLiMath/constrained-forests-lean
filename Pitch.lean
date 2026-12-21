import Shift
/-! Dyadic cells. A shift of one implements the second, deterministic,
rounding to the right endpoint, even at a grid point. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem hp_recip (k : Nat) : ((2^k:Nat):Rat)*halfPow k = 1 := by
  rw [← twoZ_half,← twoZ_nat,← twoZ_add]
  rw [show (k:Int)+ -(k:Int) = 0 by omega,twoZ,Rat.zpow_zero]

namespace Rounding
def pitch (k : Nat) (p : Rat) := baseTwo p * halfPow k
def digit (k : Nat) (v p : Rat) := (p/pitch k p + v).floor
def raw (k : Nat) (v p : Rat) := (digit k v p:Rat)*pitch k p

theorem pitch_pos (k : Nat) (p : Rat) : 0 < pitch k p := Rat.mul_pos (twoZ_pos _) (hp_pos _)

theorem base_exact (k : Nat) (p : Rat) :
    ((2^k:Nat):Rat)*pitch k p = baseTwo p := by
  unfold pitch
  rw [Rat.mul_comm (baseTwo p),← Rat.mul_assoc,hp_recip,Rat.one_mul]

theorem floor_band {p v h : Rat} {a b : Int} (hh : 0 < h)
    (h0 : 0 ≤ v) (h1 : v ≤ 1) (ha : (a:Rat)*h ≤ p) (hb : p < (b:Rat)*h) :
    (a:Rat)*h ≤ ((p/h+v).floor:Rat)*h ∧ ((p/h+v).floor:Rat)*h ≤ (b:Rat)*h := by
  have hq : (a:Rat) ≤ p/h := by
    apply Rat.le_of_mul_le_mul_right _ hh
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hh)]
    exact ha
  have hr : p/h < (b:Rat) := (Rat.div_lt_iff hh).mpr hb
  have hl : a ≤ (p/h+v).floor := Rat.le_floor_iff.mpr (by grind)
  have hu : (p/h+v).floor ≤ b := by
    have he : ¬ b+1 ≤ (p/h+v).floor := by
      rw [Rat.le_floor_iff,Rat.intCast_add,Rat.intCast_one]
      grind
    omega
  exact ⟨Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hl) (Rat.le_of_lt hh),
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hu) (Rat.le_of_lt hh)⟩

theorem raw_band (k : Nat) {p v : Rat} (hp : 0 < p) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    baseTwo p ≤ raw k v p ∧ raw k v p ≤ 2*baseTwo p := by
  let z : Int := ↑(2^k : Nat)
  have he : (z:Rat)*pitch k p = baseTwo p := by
    unfold z
    rw [Rat.intCast_natCast,base_exact]
  have he' : ((z+z:Int):Rat)*pitch k p = 2*baseTwo p := by
    rw [Rat.intCast_add,Rat.add_mul,he]
    grind
  obtain ⟨h2,h3⟩ := decade_bounds hp
  rw [← he] at h2
  rw [← he'] at h3
  have hh := floor_band (pitch_pos k p) h0 h1 h2 h3
  rw [he,he'] at hh
  exact hh

theorem grid_error {p v h : Rat} (hh : 0 < h) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    p-h ≤ ((p/h+v).floor:Rat)*h ∧ ((p/h+v).floor:Rat)*h ≤ p+h ∧
    (v = 1 → p ≤ ((p/h+v).floor:Rat)*h) := by
  obtain ⟨hx,hy⟩ := floor_interval (p/h+v)
  have h2 := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hh)
  have h3 := Rat.mul_lt_mul_of_pos_right hy hh
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hh)] at h2
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hh),Rat.add_mul,Rat.one_mul] at h3
  have h4 := Rat.mul_nonneg h0 (Rat.le_of_lt hh)
  have h5 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hh)
  refine ⟨by grind,by grind,?_⟩
  intro hv
  rw [hv,Rat.one_mul] at h3
  grind

theorem raw_mono {p q v : Rat} {k j : Nat} (hp : 0 < p) (hle : p ≤ q)
    (h0 : 0 ≤ v) (h1 : v ≤ 1) (hc : decade p = decade q → k = j) :
    raw k v p ≤ raw j v q := by
  have hq := lt_le hp hle
  by_cases he : decade p = decade q
  · have hh : pitch k p = pitch j q := by rw [pitch,pitch,baseTwo,baseTwo,he,hc he]
    unfold raw digit
    rw [hh]
    have h2 : p/pitch j q ≤ q/pitch j q := by
      apply Rat.le_of_mul_le_mul_right _ (pitch_pos j q)
      rw [Rat.div_mul_cancel (Rat.ne_of_gt (pitch_pos j q)),
        Rat.div_mul_cancel (Rat.ne_of_gt (pitch_pos j q))]
      exact hle
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr (floor_mono (Rat.add_le_add_right.mpr h2)))
      (Rat.le_of_lt (pitch_pos _ _))
  · have h2 := decade_mono hp hle
    exact Rat.le_trans (raw_band k hp h0 h1).2
      (Rat.le_trans (twoZ_gap (show decade p < decade q by omega)) (raw_band j hq h0 h1).1)

theorem raw_error (k : Nat) (p : Rat) {v : Rat} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    p-pitch k p ≤ raw k v p ∧ raw k v p ≤ p+pitch k p ∧ (v = 1 → p ≤ raw k v p) :=
  grid_error (pitch_pos k p) h0 h1
end Rounding
end ConstrainedForest

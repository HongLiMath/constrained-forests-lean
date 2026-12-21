import BandMesh
/-! Cost assigned to a group as a function of its own level.
A failed candidate is charged in full as well as for its crossings. -/
set_option autoImplicit false
namespace ConstrainedForest

def excessBill (c p n : Rat) := if n = 2 then (0:Rat) else c+p*n
theorem excess_bill_bound {c p n : Rat} (hp : 0 < p) (hc : c ≤ 2*p) (hn : n = 2 ∨ 4 ≤ n) :
    excessBill c p n ≤ p*(3*(n-2)) := by
  unfold excessBill
  rcases hn with rfl | hn
  · rw [if_pos rfl]; grind
  · have he := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt hp)
    rw [if_neg (show n ≠ 2 by grind)]
    grind

theorem excess_mean {ds : Mesh} {c p e : Rat} {n : Rat → Rat}
    (hp : 0 < p) (hc : c ≤ 2*p) (hw : ∀ v ∈ ds, 0 < v.width)
    (hn : ∀ v ∈ ds, n v.x = 2 ∨ 4 ≤ n v.x)
    (hv : area ds n ≤ 2*extent ds + 2*e) :
    area ds (fun s => excessBill c p (n s)) ≤ p*(6*e) := by
  have hh : area ds (fun s => excessBill c p (n s)) ≤ area ds (fun s => p*(3*(n s-2))) :=
    rs_mono (fun v h => Rat.mul_le_mul_of_nonneg_left
      (excess_bill_bound hp hc (hn _ h)) (Rat.le_of_lt (hw _ h)))
  rw [area_smul,area_smul,area_sub,area_const] at hh
  exact Rat.le_trans hh (Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hp))

namespace Instance.TrailSystem
open Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def chargeAt (j : Key I) (p : Trail I) (s : Rat) :=
  if H.own d j p then excessBill (H.pathCost p) (H.groupPrice d j) (H.crossCount d j p s)
  else H.groupPrice d j * H.crossCount d j p s
def objective (j : Key I) (s : Rat) := rs H.G (fun p => H.chargeAt d j p s)
def cutoff (j : Key I) := bestSample (H.bandMesh d j) (H.objective d j)
def testBill (j : Key I) := H.objective d j (H.cutoff d j)
def budgetAt (j : Key I) (p : Trail I) :=
  if H.own d j p then 6*H.excessLength d p else H.foreignTotal d p j

variable {H d} {p : Trail I} {j : Key I} {s : Rat} {y : I.Point}

theorem count_nn : 0 ≤ H.crossCount d j p s :=
  rs_nonneg (fun _ _ => ind_nonneg _)

namespace Priced
variable (h : H.Priced d)
include h
theorem cutoff_regular (hj : j ∈ H.groups d) : H.Regular d j (H.cutoff d j) :=
  (h.minimize hj (H.objective d j)).1
theorem charge_nn (hj : j ∈ H.groups d) (p : Trail I) (s : Rat) : 0 ≤ H.chargeAt d j p s := by
  have he : 0 ≤ H.groupPrice d j * H.crossCount d j p s :=
    Rat.mul_nonneg (Rat.le_of_lt (h.price_pos hj)) count_nn
  unfold chargeAt
  split
  · unfold excessBill
    split
    · exact Rat.le_refl
    · exact Rat.add_nonneg (I.trail_nn H.K p) he
  · exact he
theorem bill_nn (hj : j ∈ H.groups d) : 0 ≤ H.testBill d j :=
  rs_nonneg (fun p _ => h.charge_nn hj p _)
end Priced

namespace Placed
variable (h : H.Placed d y)
include h
theorem own_mean (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true) :
    area (H.bandMesh d j) (H.chargeAt d j p) ≤ H.groupPrice d j*(6*H.excessLength d p) := by
  have he := Rat.le_trans (h.own_band hp hj ho).2 (Rat.mul_le_mul_of_nonneg_left
    (h.own_bounds hp hj ho).2.1 (by decide +kernel))
  have hm := h.mesh_part hj
  unfold chargeAt
  simp only [ho,if_true]
  refine excess_mean (h.price_pos hj) he (fun v hv => (hm.valid v hv).1) ?_ ?_
  · intro v hv
    have hr := h.mesh_regular hj hv
    exact h.count_cases hp hj ho (Rat.le_of_lt hr.lo) hr.hi
  · rw [h.integral_count hp hj,hm.length]
    exact h.own_variation hp hj ho
theorem charge_mean (hp : p ∈ H.G) (hj : j ∈ H.groups d) :
    area (H.bandMesh d j) (H.chargeAt d j p) ≤ H.groupPrice d j*H.budgetAt d j p := by
  by_cases ho : H.own d j p = true
  · rw [budgetAt,if_pos ho]; exact h.own_mean hp hj ho
  · unfold chargeAt
    simp only [budgetAt,if_neg ho,area_smul]
    rw [h.integral_count hp hj]
    exact Rat.mul_le_mul_of_nonneg_left
      (rs_mono (fun _ hq => h.foreign_var hp hj hq ho)) (Rat.le_of_lt (h.price_pos hj))
end Placed
end Instance.TrailSystem
end ConstrainedForest

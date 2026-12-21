import Micro
import GridGap
/-! One common shift controls the total excess contribution.
The proof uses no independence assumption on the levels. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
open Kruskal
theorem micro_gap {p q v : Rat} (hp : 0 < p) (hq : 0 < q) (hv : 0 ≤ v) (h1 : v < 1)
    (ht : micro v p < micro v q) : (1+gammaCF)*micro v p ≤ micro v q := by
  have he : p ≤ q := Rat.not_lt.mp (fun h => Rat.not_lt.mpr
    (micro_mono hv h1 _ _ (Rat.le_of_lt hq) (Rat.le_of_lt h)) ht)
  have hf := (Rat.mul_lt_mul_right tax_pos).mp
    (show raw microExp v p * tax < raw microExp v q * tax from ht)
  have hd := raw_gap hp he hf
  have hb := Rat.mul_le_mul_of_nonneg_left (raw_band microExp hp hv (Rat.le_of_lt h1)).2
    (Rat.le_of_lt gamma_pos)
  have ha : gammaCF * raw microExp v p ≤ pitch microExp p := by
    rw [pitch,step_eq,Rat.mul_comm (baseTwo p),Rat.mul_comm (2:Rat) gammaCF,Rat.mul_assoc]
    exact hb
  unfold micro
  rw [← Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt tax_pos)
  rw [Rat.add_mul,Rat.one_mul]
  exact Rat.le_trans (Rat.add_le_add_left.mpr ha) hd

theorem micro_mean {ds : Mesh} {xs : List Rat} (h : Part 0 1 xs ds) {p : Rat}
    (hp : breakpoint p ∈ xs) : area ds (fun v => micro v p) = p*tax := by
  unfold micro
  rw [area_mul,raw_mean h (p:=p) (k:=microExp) hp]

theorem increment_mean {n : Nat} {ds : Mesh} {xs : List Rat} (h : Part 0 1 xs ds)
    (U : Group n → Rat) (qs : Log n) (z : Rat)
    (h0 : breakpoint z ∈ xs) (hq : ∀ p ∈ qs, breakpoint p.p ∈ xs) :
    area ds (fun v => increments U (micro v) z qs) = increments U id z qs * tax := by
  induction qs generalizing z with
  | nil => simp [area,increments]
  | cons q qs ih =>
    have hh := hq q List.mem_cons_self
    simp only [increments]
    rw [area_add,area_mul,area_sub,micro_mean h hh,micro_mean h h0,
        ih q.p hh (fun p hp => hq p (List.mem_cons_of_mem _ hp))]
    exact (show ∀ a b c x t : Rat, (a*t-b*t)*c+x*t=((a-b)*c+x)*t by intros; grind) _ _ _ _ _
end ConstrainedForest.Rounding

namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Rounding
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def breaks := (0::fees H.P d).map breakpoint
def chosenShift := Rounding.pick (H.breaks d) (fun v => H.gaps d (micro v))
def microPrice := micro (H.chosenShift d)

theorem shift_spec : 0 < H.chosenShift d ∧ H.chosenShift d < 1 ∧
    H.gaps d (H.microPrice d) ≤ H.gaps d id*tax := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := Rounding.pick_spec (H.breaks d) (fun v => H.gaps d (micro v))
  refine ⟨h1,h2,?_⟩
  have hx : breakpoint 0 ∈ H.breaks d := by simp [breaks]
  have hh : ∀ q ∈ run H.P d, breakpoint q.p ∈ H.breaks d :=
    fun q hq => List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,hq,rfl⟩),rfl⟩
  unfold gaps at h3
  rw [increment_mean (mesh_spec (by decide +kernel) _) _ _ _ hx hh] at h3
  exact h3

theorem micro_zero' : H.microPrice d 0 = 0 :=
  micro_zero (Rat.le_of_lt (H.shift_spec d).1) (H.shift_spec d).2.1

theorem micro_up {p : Rat} (hp : 0 ≤ p) :
    p ≤ H.microPrice d p ∧ H.microPrice d p ≤ (1+5*gammaCF)*p :=
  micro_bounds hp (Rat.le_of_lt (H.shift_spec d).1) (H.shift_spec d).2.1

theorem micro_order : MonoOn (H.microPrice d) :=
  micro_mono (Rat.le_of_lt (H.shift_spec d).1) (H.shift_spec d).2.1

theorem micro_spacing {p q : Rat} (hp : 0 < p) (hq : 0 < q)
    (ht : H.microPrice d p < H.microPrice d q) :
    (1+gammaCF)*H.microPrice d p ≤ H.microPrice d q :=
  micro_gap hp hq (Rat.le_of_lt (H.shift_spec d).1) (H.shift_spec d).2.1 ht

theorem micro_gaps (h : H.Protected) (hn : Nonneg H.P d) (hb : H.gaps d id ≤ 2*H.Dstar d) :
    0 ≤ H.gaps d (H.microPrice d) ∧ H.gaps d (H.microPrice d) ≤ 4*H.Dstar d := by
  refine ⟨h.gaps_nonnegative hn (H.micro_order d),Rat.le_trans (H.shift_spec d).2.2 ?_⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left tax_le (h.gaps_nonnegative hn id_mono))
    ((show ∀ a b : Rat, a ≤ 2*b → a*2 ≤ 4*b by intros; grind) _ _ hb)

end ConstrainedForest.Instance.TrailSystem

import BuyStar
/-! Budget for all trail losses, including access trails and loops.
The unrounded degree-increment term is stored at twice its paper value. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
def correction (r p : Rat) := posPart (r/2-1)*p
theorem correct_ge {r p : Rat} (hp : 0 ≤ p) : p*(r-2) ≤ 2*correction r p := by
  have he := Rat.mul_le_mul_of_nonneg_right (posPart_bounds (r/2-1)).2 hp
  have ha := congrArg (fun t => t*p) (twice_half r)
  dsimp only at ha
  unfold correction
  grind

theorem correct_upper {r p l : Rat} (hl : 0 < l) (hr : r ≤ 2+12*l) (hp : 0 ≤ p) :
    correction r p ≤ 6*l*p := by
  apply Rat.mul_le_mul_of_nonneg_right _ hp
  have := twice_half r
  exact posPart_le (by grind) (by grind)

def deficit (W L r p : Rat) := W-L+correction r p

theorem pay_arith {b L W p r g : Rat} (hp : 0 ≤ p) (he : 2*(b-L) = g-p*(r-2)) :
    2*(W-b)+g ≤ 2*deficit W L r p := by
  have := correct_ge (r:=r) hp
  unfold deficit
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem)
def Dstar (d : Table I.n) := deficit H.massCost (mst H.P d) H.r₀ (root H.P d)
def excessLength (d : Table I.n) (p : Off.Wire I.n I.m) :=
  Off.Wire.value (I.paid H.K) p - Off.Wire.levelPrice H.P d p
def endLoss (d : Table I.n) := I.copySize * rs H.G (H.excessLength d)

theorem loss_eq (d : Table I.n) : H.endLoss d = H.massCost - H.bill d id := by
  unfold endLoss excessLength massCost bill
  rw [rs_sub]
  exact (show ∀ x y z : Rat, x*(y-z) = x*y-x*z by intros; grind) _ _ _

theorem d_pay (h : H.Protected) {d : Table I.n} (hn : Nonneg H.P d) :
    2*H.endLoss d + H.gaps d id ≤ 2*H.Dstar d := by
  rw [H.loss_eq]
  exact pay_arith (root_bounds hn).1 (h.price_identity _)

theorem paid_bounds (h : H.Protected) {d : Table I.n} (hn : Nonneg H.P d)
    (hl : ∀ p ∈ H.G, Off.Wire.levelPrice H.P d p ≤ Off.Wire.value (I.paid H.K) p) :
    0 ≤ H.endLoss d ∧ 0 ≤ H.gaps d id ∧ H.endLoss d ≤ H.Dstar d ∧ H.gaps d id ≤ 2*H.Dstar d := by
  have h0 : 0 ≤ H.endLoss d := by
    apply Rat.mul_nonneg (Rat.le_of_lt I.copy_pos)
    exact rs_nonneg (fun p hp => (show ∀ a b : Rat, a ≤ b → 0 ≤ b-a by intros; grind) _ _ (hl p hp))
  have hg := h.gaps_nonnegative hn id_mono
  have aux : ∀ x y z : Rat, 0 ≤ x → 0 ≤ y → 2*x+y ≤ 2*z → x ≤ z ∧ y ≤ 2*z := by
    intros; grind
  exact ⟨h0,hg,aux _ _ _ h0 hg (H.d_pay h hn)⟩
end Instance.TrailSystem
end ConstrainedForest

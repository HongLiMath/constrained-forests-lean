import FourTypes
/-! Charge changes of the chosen hue to changes of the four bits. Along any directed walk only the endpoints of the rank sum remain. -/
set_option autoImplicit false
namespace ConstrainedForest.FourWay
open Paint
variable {α : Type} {R : Leg α → Prop} {x y z : α} {es : List (Leg α)} {b c : Bool}

namespace Types
variable (P Q : Types)
theorem transition :
    ink P.tone Q.tone ≤ ink (P.left false) (Q.left false)+ink (P.left true) (Q.left true)+
      ink (Q.right false) (P.right false)+ink (Q.right true) (P.right true) := by
  have ha := ink_nn (P.left false) (Q.left false)
  have hb := ink_nn (P.left true) (Q.left true)
  have hc := ink_nn (Q.right false) (P.right false)
  have hd := ink_nn (Q.right true) (P.right true)
  have hz := ink_le P.tone Q.tone
  by_cases h1 : P.left false=Q.left false
  · by_cases h2 : P.left true=Q.left true
    · by_cases h3 : Q.right false=P.right false
      · by_cases h4 : Q.right true=P.right true
        · have he : P.tone=Q.tone := by rw [tone,tone,h1,h2,h3,h4]
          rw [he,ink_same];grind
        rw [ink_one h4];grind
      rw [ink_one h3];grind
    rw [ink_one h2];grind
  rw [ink_one h1];grind

theorem rank_step : ink P.tone Q.tone + P.rank ≤ Q.rank+2*P.flaws Q := by
  have ha := (bit_step (P.left false) (Q.left false)).1
  have hb := (bit_step (P.left true) (Q.left true)).1
  have hc := (bit_step (Q.right false) (P.right false)).2
  have hd := (bit_step (Q.right true) (P.right true)).2
  have he := P.transition Q
  unfold rank flaws
  grind
theorem reverse_pair : ink P.tone Q.tone ≤ P.flaws Q+Q.flaws P := by
  have ha := P.rank_step Q
  have hb := Q.rank_step P
  rw [ink_comm Q.tone] at hb
  grind
end Types

variable (F : α → Types)
theorem faults_nn (e : Leg α) : 0≤faults F e := Types.flaws_nn _ _
theorem fault_sum (es : List (Leg α)) : 0≤rs es (faults F) := rs_nonneg (fun e _ => faults_nn F e)

theorem walk_rank (h : Walk R x es y) :
    changes es (tones F)+(F x).rank ≤ (F y).rank + 2*rs es (faults F) := by
  induction h with
  | nil =>
    rw [changes,rs_nil,rs_nil,Rat.mul_zero,Rat.zero_add,Rat.add_zero]
    exact Rat.le_refl
  | @cons e es z _ _ ih =>
    change line (tones F) e + changes es (tones F) + _ ≤ _+2*(faults F e + rs es (faults F))
    have hh : line (tones F) e+(F e.x).rank ≤ (F e.y).rank+2*faults F e := Types.rank_step _ _
    grind

theorem rough_walk (h : Walk R x es y) (u v : Color 2) :
    ink u (tones F x)+changes es (tones F)+ink (tones F y) v ≤ 6+2*rs es (faults F) := by
  have h1 := walk_rank F h
  have h2 := (F x).rank_range.1
  have h3 := (F y).rank_range.2
  have h4 := ink_le u (tones F x)
  have h5 := ink_le (tones F y) v
  grind
end ConstrainedForest.FourWay

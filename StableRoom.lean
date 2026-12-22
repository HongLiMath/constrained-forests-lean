import DensityBounds
/-! The stable threshold gap gives the same density room as a perturbed optimum. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

namespace System
variable (s : System V h w)
include s

theorem portion_excess (hu : Subfamily V U) :
    rs U (fun a => h a-2) ≤ rs V (fun a => h a-2) := by
  apply rs_included hu.unique hu.incl
  intro x hx
  have := s.degree hx
  grind

theorem gap_room {b : Rat} (hm : 2 ≤ V.length)
    (he : cut h w V ≤ 2+e) (hg : Gap V h w b)
    (ht : 0 ≤ t) (hc : rs V (fun a => h a-2) + (e+t)*(2*(V.length:Rat)) ≤ b) :
    Room w V t := by
  intro U hu hi hl
  have h1 := hg _ hu hi hl
  have h2 := s.portion_excess hu
  have h3 := s.dense_lower hm he
  have h4 := s.total_nn hm
  have h5 := density_identity hi h w
  have h6 := cast_many hi
  have h7 := cast_less hl
  have h8 := Rat.mul_le_mul_of_nonneg_left (show 2*((U.length:Rat)-1) ≤
    2*(V.length:Rat) by grind) (show 0 ≤ e+t by grind)
  apply Rat.not_lt.mp
  intro hn
  have h9 := Rat.mul_lt_mul_of_pos_right (show 1-density w U < e+t by grind)
    (show 0 < 2*((U.length:Rat)-1) by grind)
  grind

omit s in
theorem child_sum (hv : ∀ x ∈ V, h x ≤ 2+e) :
    rs V (fun a => h a-2) ≤ (V.length:Rat)*e := by
  rw [←rs_const]
  apply rs_mono
  intro a ha
  have := hv _ ha
  grind

end System
end ConstrainedForest.Cuts

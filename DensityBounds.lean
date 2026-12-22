import DensitySlack
/-! Degree bounds translate to lower and upper bounds on the number of edges per unit of rank. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

namespace System
variable (s : System V h w)
include s

theorem surplus (hu : InSet V U) : 0 ≤ rs U (fun x => h x - 2) := by
  apply rs_nonneg
  intro x hx
  have := s.degree (hu _ hx)
  grind

theorem total_nn (hm : 2 ≤ V.length) : 2 ≤ cut h w V := by
  apply s.lower V ⟨s.unique,whole _⟩
  exact List.exists_mem_of_ne_nil V (by intro hh; rw [hh] at hm; contradiction)

theorem dense_lower (hm : 2 ≤ V.length) (he : cut h w V ≤ 2+e) :
    1-e ≤ density w V := by
  have hi := density_identity hm h w
  have hh := cast_many hm
  have ht := s.total_nn hm
  have hn := s.surplus (whole _)
  apply Rat.not_lt.mp
  intro hl
  have hm' : 0 ≤ 1-density w V := by grind
  have hz : 1 ≤ 2*((V.length:Rat)-1) := by grind
  have hh' := Rat.mul_le_mul_of_nonneg_left hz hm'
  rw [Rat.mul_one] at hh'
  grind

theorem dense_upper (hm : 2 ≤ V.length) (he : rs V (fun x => h x-2) ≤ 1) :
    density w V ≤ 2 := by
  have hi := density_identity hm h w
  have hh := cast_many hm
  have ht := s.total_nn hm
  apply Rat.not_lt.mp
  intro hl
  have hx : 0 < 2*((V.length:Rat)-1) := by grind
  have hm' := Rat.mul_lt_mul_of_pos_right (show 1-density w V < -1 by grind) hx
  grind

theorem selection_floor (p : Selected V w t S) (ht : 0 ≤ t)
    (he : cut h w V ≤ 2+e) : 1-(e+(V.length:Rat)*t) ≤ density w S := by
  have h1 := s.dense_lower (Nat.le_trans p.many p.inside.size) he
  have h2 := p.loss s.unique ht
  grind

end System
end ConstrainedForest.Cuts

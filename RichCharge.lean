import TwoPorts
/-! A short set of vertices can carry only a bounded incident volume. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α] {f : α → α}
namespace Sparse
variable (s : Sparse V h w G t)
include s


theorem positive : 0 ≤ t :=
  Rat.le_trans ((s.light_ok G).pos (whole _) (whole _)) s.omitted

theorem incoming (hc : Subfamily V C) (hr : Subfamily V R) (hn : C.length ≤ 10) :
    vol w R C ≤ (C.length:Rat)*2 + 10*t := by
  rw [s.swap hr.incl hc.incl]
  have ht : vol w C R ≤ rs C (fun _ => 2+t) := by
    apply rs_mono
    intro a ha
    have h1 := s.outer _ (hc.incl _ ha)
    have h2 := s.peak _ (hc.incl _ ha)
    have h3 := rs_included hr.unique hr.incl (fun _ hb => s.nn _ (hc.incl _ ha) _ hb)
    unfold out at h1
    grind
  rw [rs_const,Rat.mul_add] at ht
  have ha := Rat.natCast_le_natCast.mpr hn
  rw [Rat.natCast_ofNat] at ha
  exact Rat.le_trans ht (price_add Rat.le_refl (Rat.mul_le_mul_of_nonneg_right ha s.positive))

theorem empty_bound (hr : Subfamily V R)
    (he : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬Adj G a b) :
    (R.length:Rat)*2-t ≤ cut h w R := by
  have h1 : vol w R R = vol (light G w) R R := by
    apply rs_congr
    intro a ha
    apply rs_congr
    intro b hb
    by_cases hh : a=b
    · subst b
      simp [light,s.diag _ (hr.incl _ ha)]
    · exact (if_neg (he _ ha _ hb hh)).symm
  have h2 := s.small hr hr
  have h3 : rs R (fun _ => 2) ≤ rs R h := rs_mono fun _ ha => s.degree (hr.incl _ ha)
  rw [rs_const] at h3
  unfold cut
  grind

end Sparse
end ConstrainedForest.Cuts

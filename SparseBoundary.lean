import LightMatrix
/-! The only unaccounted connections from a set with known neighbors are omitted light pairs. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
namespace Sparse
variable (s : Sparse V h w G t)
include s

theorem small (hu : Subfamily V U) (hs : Subfamily V S) :
    vol (light G w) U S ≤ t :=
  Rat.le_trans ((s.light_ok G).mono hu hs (whole _) (whole _) hu.incl hs.incl) s.omitted

theorem across (hu : Subfamily V U) (hs : Subfamily V S)
    (he : ∀ x ∈ U, ∀ y ∈ S, ¬Adj G x y) : vol w U S ≤ t := by
  have hh : vol w U S = vol (light G w) U S :=
    rs_congr fun a ha => rs_congr fun b hb => (if_neg (he a ha b hb)).symm
  rw [hh]
  exact s.small hu hs

theorem row_part (hx : x ∈ V) (hu : InSet V U) :
    rs V (fun y => ind (decide (y ∈ U))*w x y) ≤ rs U (w x) := by
  rw [←rs_filter]
  exact rs_included (s.unique.sublist List.filter_sublist)
    (fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2)
    (fun _ hy => s.nn _ hx _ (hu _ hy))

theorem row_sum (hx : x ∈ V) (hu : InSet V U) (hc : InSet V C)
    (he : ∀ y ∈ V, Adj G x y → y ∈ U ∨ y ∈ C) :
    rs V (w x) ≤ rs U (w x)+rs C (w x)+rs V (light G w x) := by
  apply Rat.le_trans _ (price_add (price_add (s.row_part hx hu) (s.row_part hx hc)) Rat.le_refl)
  rw [←rs_add,←rs_add]
  apply rs_mono
  intro y hy
  have hn := s.nn _ hx _ hy
  by_cases hu' : y ∈ U <;> by_cases hc' : y ∈ C <;>
    simp [hu',hc',light] <;> split <;> grind

theorem boundary (hu : Subfamily V U) (hc : InSet V C)
    (he : ∀ x ∈ U, ∀ y ∈ V, Adj G x y → y ∈ U ∨ y ∈ C) :
    cut h w U ≤ rs U (out h w V)+vol w U C+t := by
  have hm : vol w U V ≤ vol w U U+vol w U C+vol (light G w) U V := by
    unfold vol
    rw [←rs_add,←rs_add]
    exact rs_mono fun x hx => s.row_sum (hu.incl _ hx) hu.incl hc (he _ hx)
  have hg := s.small hu ⟨s.unique,whole _⟩
  rw [System.cut_out (V:=V)]
  grind
end Sparse
end ConstrainedForest.Cuts

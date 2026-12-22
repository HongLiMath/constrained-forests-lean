import GapIntact
/-! An additive account for cutting at articulation vertices. Each child excess and each omitted incidence is paid once. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
def weight (h : α → Rat) (w : α → α → Rat) (G : FG.Graph α) (S : List α) :=
  cut h w S + rs S (fun a => h a-2) + vol (light G w) S S

theorem same_weight (hd : S.Nodup) (hd' : R.Nodup) (he : ∀ x, x ∈ S ↔ x ∈ R) :
    weight h w G S = weight h w G R := by
  unfold weight
  rw [same_cut hd hd' he, same_sum hd hd' he]
  have hx : vol (light G w) S S = vol (light G w) R R := by
    unfold vol
    rw [same_sum hd hd' he]
    exact rs_congr fun _ _ => same_sum hd hd' he _
  rw [hx]

namespace System
variable (s : System V h w)
include s
theorem cut_le_weight (hs : Subfamily V S) (G : FG.Graph α) :
    cut h w S ≤ weight h w G S := by
  have hh : 0 ≤ rs S (fun a => h a - 2) := rs_nonneg fun _ hx =>
    by have := s.degree (hs.incl _ hx); grind
  have hg := (s.light_ok G).pos hs.incl hs.incl
  unfold weight
  grind

theorem weight_min (hs : Subfamily V S) (hn : ∃ x, x ∈ S) (G : FG.Graph α) :
    2 ≤ weight h w G S := Rat.le_trans (s.lower S hs hn) (s.cut_le_weight hs G)

theorem split_add (hs : Subfamily V S) (p : Separation S G U W) :
    weight h w G U + weight h w G W = weight h w G S := by
  have hl := (hs.trans p.left).incl
  have hr := (hs.trans p.right).incl
  have hm := s.merge hl hr h
  have hx : vol (light G w) U W = vol w U W := by
    exact rs_congr fun _ ha => rs_congr fun _ hb => if_neg (p.missing _ ha _ hb)
  rw [same_weight hs.unique p.wholeSet.unique p.equiv]
  unfold weight
  rw [rs_append,vol_left,vol_right,vol_right,(s.light_ok G).swap hr hl,hx]
  grind
end System
end ConstrainedForest.Cuts

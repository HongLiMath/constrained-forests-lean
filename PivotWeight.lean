import SplitWeight
/-! Removal of one pivot can increase the account by at most two. Splitting then recovers that amount. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
namespace System
variable (s : System V h w)
include s

omit [DecidableEq α] in
theorem row_cap (hx : x ∈ V) (hr : Subfamily V R) : vol w R [x] ≤ h x := by
  rw [s.swap hr.incl (one_in hx),vol_single]
  have h1 := s.outer _ hx
  unfold out at h1
  have h2 := rs_included hr.unique hr.incl (fun _ ha => s.nn _ hx _ ha)
  grind

theorem remove_pay (hs : Subfamily V S) (hx : x ∈ S) (G : FG.Graph α) :
    weight h w G (without S x) ≤ weight h w G S+2 := by
  have hr := without_sub hs.unique x
  have ht := hs.trans hr
  have hx' := hs.incl _ hx
  have hi := back_in hx hs.unique ⟨hr.unique,whole _⟩
  have he : ∀ a, a ∈ S ↔ a ∈ without S x++[x] := by
    intro a
    rw [List.mem_append,mem_without,List.mem_singleton]
    grind
  have hh := s.merge ht.incl (one_in hx') h
  rw [s.one hx' h,←same_cut hs.unique hi.unique he h w] at hh
  have hc := s.row_cap hx' ht
  have hl := (s.light_ok G).mono ht ht hs.incl hs.incl hr.incl hr.incl
  have hk := same_sum hs.unique hi.unique he (fun a => h a - 2)
  rw [rs_append] at hk
  simp only [rs_cons,rs_nil,Rat.add_zero] at hk
  unfold weight
  grind

theorem branches_pay (hs : Subfamily V S) (hx : x ∈ S)
    (p : Separation (without S x) G U W) :
    weight h w G U ≤ weight h w G S ∧ weight h w G W ≤ weight h w G S := by
  have hr := hs.trans (without_sub hs.unique x)
  have h1 := s.weight_min (hr.trans p.left) p.a G
  have h2 := s.weight_min (hr.trans p.right) p.b G
  have h3 := s.split_add hr p
  have h4 := s.remove_pay hs hx G
  grind
theorem sides_pay (hs : Subfamily V S) (p : Separation S G U W) :
    weight h w G U ≤ weight h w G S ∧ weight h w G W ≤ weight h w G S := by
  have h1 := s.weight_min (hs.trans p.left) p.a G
  have h2 := s.weight_min (hs.trans p.right) p.b G
  have h3 := s.split_add hs p
  grind

end System
end ConstrainedForest.Cuts

import TwoWaySplit
/-! Two separated sides with a common pivot. Each enlarged side is a proper subset. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
theorem back_in (hx : x ∈ V) (hd : V.Nodup) (hu : Subfamily (without V x) U) :
    Subfamily V (U++[x]) := by
  refine ⟨List.nodup_append.mpr ⟨hu.unique,by simp,?_⟩,
    append_in ((without_sub hd x).trans hu).incl (one_in hx)⟩
  intro a ha b hb he
  exact (mem_without.mp (hu.incl _ ha)).2 (he.trans (List.mem_singleton.mp hb))

namespace Separation
variable (p : Separation (without V x) G U W)
include p

theorem pivot_eq (y : α) (hx : x ∈ V) : y ∈ V ↔ y ∈ (U++W)++[x] := by
  rw [List.mem_append,←p.equiv,mem_without,List.mem_singleton]
  grind

theorem pivot_len (hd : V.Nodup) (hx : x ∈ V) : U.length+W.length+1=V.length := by
  have hh := back_in hx hd p.wholeSet
  have ht := Nat.le_antisymm hh.size (length_included hd (fun a => (p.pivot_eq a hx).mp))
  simpa using ht

theorem nonsingle (hd : V.Nodup) (hx : x ∈ V) :
    (2 ≤ (U++[x]).length ∧ (U++[x]).length < V.length) ∧
    (2 ≤ (W++[x]).length ∧ (W++[x]).length < V.length) := by
  obtain ⟨a,ha⟩ := p.a
  obtain ⟨b,hb⟩ := p.b
  have h1 := List.length_pos_of_mem ha
  have h2 := List.length_pos_of_mem hb
  have h3 := p.pivot_len hd hx
  simp
  omega

theorem pivot_cut (m : Matrix V w) (hd : V.Nodup) (hx : x ∈ V) (h : α → Rat) :
    cut h w (U++[x])+cut h w (W++[x]) =
      cut h w V + h x + 2*vol w U W := by
  have hl := (without_sub hd x).trans p.left
  have hr := (without_sub hd x).trans p.right
  have h1 := m.merge hl.incl hr.incl h
  have h2 := m.merge hl.incl (one_in hx) h
  have h3 := m.merge hr.incl (one_in hx) h
  have h4 := m.merge (append_in hl.incl hr.incl) (one_in hx) h
  have h5 := same_cut hd (back_in hx hd p.wholeSet).unique (fun y => p.pivot_eq y hx) h w
  rw [← h5,vol_left] at h4
  have h6 := m.one hx h
  grind
end Separation
end ConstrainedForest.Cuts

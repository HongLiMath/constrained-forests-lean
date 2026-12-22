import IntactHull
/-! A vertex with no discarded fiber has no neighbors outside the block. Connectivity then lifts after deletion. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

def fibers (V : List α) (f : α → α) (x : α) :=
  V.filter fun y => decide (y ≠ x ∧ f y=x)
def ports (V C : List α) (f : α → α) :=
  C.filter fun x => !(fibers V f x).isEmpty
variable {f : α → α}

theorem in_fibers : y ∈ fibers V f x ↔ y ∈ V ∧ y ≠ x ∧ f y=x := by simp [fibers]
theorem in_ports : x ∈ ports V C f ↔ x ∈ C ∧ ∃ y, y ∈ fibers V f x := by
  rw [ports,List.mem_filter]
  cases fibers V f x <;> simp

namespace Projection
variable (h : Projection V G C f)
include h
theorem closed (hx : x ∈ C) (hn : x ∉ ports V C f) (hy : y ∈ V) (he : Adj G x y) :
    y ∈ C := by
  by_cases hh : f y=f x
  · by_cases hv : y=x
    · exact hv.symm ▸ hx
    exact False.elim (hn (in_ports.mpr ⟨hx,_,in_fibers.mpr
      ⟨hy,hv,hh.trans (h.fixes _ hx)⟩⟩))
  · exact h.exits _ hy _ (h.inside.incl _ hx) he.symm hh

theorem lift_delete (hv : Joins V G) (hd : InSet C U) (hp : ∀ x ∈ U, x ∉ ports V C f)
    (hj : Joins (removePath C U) G) : Joins (removePath V U) G := by
  intro X hx
  have hi : InSet (removePath V U) (removePath C U) := by
    intro a ha
    exact mem_removePath.mpr ⟨h.inside.incl _ (mem_removePath.mp ha).1,(mem_removePath.mp ha).2⟩
  have hk := hj X (hx.restrict hi)
  let c := (removePath C U).any X
  let Y := fun a => if a ∈ U then c else X a
  have hy : ∀ a ∈ C, Y a = c := by
    intro a ha
    unfold Y
    split
    · rfl
    next hn => exact (hk.label (mem_removePath.mpr ⟨ha,hn⟩)).symm
  have he : Coherent V G Y := by
    intro a ha b hb hab
    by_cases h1 : a ∈ U
    · exact (hy a (hd _ h1)).trans (hy b (h.closed (hd _ h1) (hp _ h1) hb hab)).symm
    by_cases h2 : b ∈ U
    · exact (hy a (h.closed (hd _ h2) (hp _ h2) ha hab.symm)).trans (hy b (hd _ h2)).symm
    simpa only [Y,if_neg h1,if_neg h2] using hx a (mem_removePath.mpr ⟨ha,h1⟩) b
      (mem_removePath.mpr ⟨hb,h2⟩) hab
  intro a ha b hb
  obtain ⟨ha',ha''⟩ := mem_removePath.mp ha
  obtain ⟨hb',hb''⟩ := mem_removePath.mp hb
  simpa only [Y,if_neg ha'',if_neg hb''] using hv Y he _ ha' _ hb'
end Projection
end ConstrainedForest.FG

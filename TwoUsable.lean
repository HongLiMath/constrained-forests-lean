import PivotNeighbor
/-! Every vertex of a two-vertex-connected graph on at least three vertices has two usable neighbors. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

namespace Intact
variable (h : Intact V G) (hm : 3 ≤ V.length) (hw : w ∈ V)
include h hm hw

theorem avoiding (hz : z ∈ V) (hn : w ≠ z) : ∃ b, Usable V G w b ∧ b ≠ z := by
  obtain ⟨a,ha,ho⟩ := fresh_from (U:=[w,z]) h.unique (by simp; omega)
  have h1 : a ≠ w := fun he => ho (by simp [he])
  have h2 : a ≠ z := fun he => ho (by simp [he])
  obtain ⟨c,_,b,hb,hcw,hbw,he⟩ := (h.delete z hz).cross_to
    (mem_without.mpr ⟨hw,hn⟩) (mem_without.mpr ⟨ha,h2⟩)
    (show w ∈ [w] by simp) (by simp [h1])
  have hc := List.mem_singleton.mp hcw
  subst c
  obtain ⟨hv,hbz⟩ := mem_without.mp hb
  have hr : Remainder V G w z b [z] :=
    ⟨hv,by simpa using hbw,he,⟨by simp,fun _ hx => (List.mem_singleton.mp hx).symm ▸ hz⟩,
      single_joins _ _,by simp [hn],by simp [hbz],by simp⟩
  exact hr.finish h hw (k:=V.length) (Nat.le_add_left ..)

theorem two_neighbors : ∃ a b, Usable V G w a ∧ Usable V G w b ∧ a ≠ b := by
  obtain ⟨z,hz,ho⟩ := fresh_from (U:=[w]) h.unique (by simp; omega)
  obtain ⟨a,ha,_⟩ := h.avoiding hm hw hz (fun he => ho (by simp [he]))
  obtain ⟨b,hb,hn⟩ := h.avoiding hm hw ha.right ha.ne
  exact ⟨a,b,ha,hb,Ne.symm hn⟩
end Intact
end ConstrainedForest.FG

#print axioms ConstrainedForest.FG.Intact.two_neighbors

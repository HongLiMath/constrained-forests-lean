import TreeRestriction
/-! The local cut can be read before the choices above the block have been fixed. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {F : Branch n → Graph (Fin n)} {D : Book n} {keep : Mask n → Bool}

def withinLabel (u : Table n) (L : Book n) (F : Branch n → Graph (Fin n))
    (B : Mask n) (i : Edge (Fin n)) := shore (verts B) (withinTree u L F B) i

namespace Joined
variable (h : Joined u P L F)
include h

theorem induced (ha : IsBlock P L A) (he : e ∈ frame u P L F)
    (hx : A e.1=true) (hy : A e.2=true) : e ∈ withinTree u L F A :=
  h.global.induced_mem he (h.under ha) (h.within ha).connected
    (mem_verts.mpr hx) (mem_verts.mpr hy)

theorem restrict (ha : IsBlock P L A) (he : e ∈ withinTree u L F A) (hx : A x=true) :
    withinLabel u L F A e x = shore (verts P) (frame u P L F) e x :=
  h.global.induced_shore (h.within ha) (h.under ha) he (mem_verts.mpr hx)

theorem prolong (ha : IsBlock P L A) (hb : IsBlock P L B) (hs : sub A B) :
    InSet (withinTree u L F B) (withinTree u L F A) := by
  intro i hi
  obtain ⟨h1,h2⟩ := (h.within ha).support _ hi
  exact h.induced hb (h.under ha _ hi) (hs _ (mem_verts.mp h1)) (hs _ (mem_verts.mp h2))

theorem inherits (ha : IsBlock P L A) (hb : IsBlock P L B) (hs : sub A B)
    (he : e ∈ withinTree u L F A) (hx : A x=true) :
    withinLabel u L F A e x = withinLabel u L F B e x :=
  (h.within hb).induced_shore (h.within ha) (h.prolong ha hb hs) he (mem_verts.mpr hx)

theorem constant (ha : IsBlock P L A) (he : e ∈ frame u P L F)
    (ho : ¬(A e.1=true ∧ A e.2=true)) :
    Constant (verts A) (shore (verts P) (frame u P L F) e) := by
  apply (h.global.fundamental he).constant_off (h.under ha) (h.within ha).connected
  intro hh
  obtain ⟨h1,h2⟩ := (h.within ha).support _ hh
  exact ho ⟨mem_verts.mp h1,mem_verts.mp h2⟩

omit h in
theorem link_in (hq : q ∈ L) (he : e ∈ F q) (u : Table n) (P : Mask n) : e ∈ frame u P L F := frame_has hq he _ _
end Joined
end ConstrainedForest.Strata

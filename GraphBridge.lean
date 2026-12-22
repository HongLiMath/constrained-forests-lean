import GraphTree
/-! Every tree edge has a fundamental cut. Crossing it with any
other edge permits a swap and determines the sides uniquely up to flip. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} {V : List α} {T : Graph α} {e f : Edge α}
    {X Y : BSet α} {x y : α}

structure Bridge (T : Graph α) (e : Edge α) (X : BSet α) : Prop where
  edge : e ∈ T
  crosses : X e.1 ≠ X e.2
  others : ∀ i ∈ T, i ≠ e → X i.1 = X i.2

theorem Bridge.only (h : Bridge T e X) (hi : f ∈ T) : X f.1 ≠ X f.2 ↔ f=e := by
  constructor
  · intro hd
    exact Classical.byContradiction fun hh => hd (h.others _ hi hh)
  · rintro rfl; exact h.crosses

theorem parity_eq (a b c d : Bool) : ((a != c) = (b != d)) ↔ (a ≠ b ↔ c ≠ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem Bridge.agree (h : Bridge T e X) (g : Bridge T e Y) (hc : Connected V T)
    (hx : x ∈ V) (hy : y ∈ V) : X x ≠ X y ↔ Y x ≠ Y y := by
  have hs : Stable T (fun v => X v != Y v) := by
    intro i hi
    exact (parity_eq _ _ _ _).mpr ((h.only hi).trans (g.only hi).symm)
  exact (parity_eq _ _ _ _).mp (hc _ hs _ hx _ hy)

variable [DecidableEq α]
theorem Stable.restore (h : Stable (T.erase e) X) (he : X e.1 = X e.2) : Stable T X := by
  intro i hi
  by_cases hh : i=e
  · rw [hh]; exact he
  · exact h i ((List.mem_erase_of_ne hh).mpr hi)

namespace Tree
variable (t : Tree V T)
include t
theorem disconnects (he : e ∈ T) : ¬ Connected V (T.erase e) := by
  intro hc
  have ht := hc.size_le t.unique (t.support.mono (fun _ hi => List.mem_of_mem_erase hi))
  rw [List.length_erase_of_mem he,← t.size] at ht
  have hp : 0 < T.length := List.length_pos_of_mem he
  omega

theorem bridge (he : e ∈ T) : ∃ X, Bridge T e X := by
  apply Classical.byContradiction
  intro hn
  apply t.disconnects he
  intro X hx
  by_cases hd : X e.1 = X e.2
  · exact t.connected _ (hx.restore hd)
  · exact False.elim (hn ⟨X,he,hd,fun i hi hh => hx i ((List.mem_erase_of_ne hh).mpr hi)⟩)

theorem nonloop (he : e ∈ T) : e.1 ≠ e.2 := by
  obtain ⟨X,hx⟩ := t.bridge he
  exact fun hh => hx.crosses (congrArg X hh)
theorem no_repetition (he : e ∈ T) : e ∉ T.erase e := by
  intro hh
  apply t.disconnects he
  exact t.connected.mono fun i hi => by
    by_cases hi' : i=e
    · rw [hi']; exact hh
    · exact (List.mem_erase_of_ne hi').mpr hi

theorem replace (h : Bridge T e X) (hf : f.1 ∈ V ∧ f.2 ∈ V) (hc : X f.1 ≠ X f.2) :
    Tree V (f::T.erase e) := by
  refine ⟨t.unique,?_,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hf
    · exact t.support i (List.mem_of_mem_erase hi)
  · intro Y hy
    have hs : Stable (T.erase e) Y := hy.subset fun _ hi => List.mem_cons_of_mem _ hi
    by_cases he : Y e.1 = Y e.2
    · exact t.connected Y (hs.restore he)
    · have hg : Bridge T e Y :=
        ⟨h.edge,he,fun i hi hh => hs _ ((List.mem_erase_of_ne hh).mpr hi)⟩
      exact False.elim (((h.agree hg t.connected hf.1 hf.2).mp hc) (hy f List.mem_cons_self))
  · have hp := List.length_pos_of_mem h.edge
    rw [List.length_cons,List.length_erase_of_mem h.edge,← t.size]
    omega
end Tree
end ConstrainedForest.FG

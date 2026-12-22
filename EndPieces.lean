import PathEnds
/-! Each edge separates the two end pieces. All remaining vertices lie between their cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {D X Y Z : Mask n}

namespace LineSplits
variable (h : LineSplits A V) (hv : ∃ U, U ∈ V)
include h hv

omit h in
theorem first : firstEnd V ∈ V := (first_spec hv).1

theorem far_live : ∃ Y, Y ∈ farEnds V (firstEnd V) :=
  ⟨_,farEnds_iff.mpr ⟨h.flip _ (first hv),diff_disjoint _ _⟩⟩
theorem last : lastEnd V ∈ V ∧ disj (lastEnd V) (firstEnd V) :=
  farEnds_iff.mp (first_spec (h.far_live hv)).1

theorem first_side (hx : X ∈ V) :
    sub (firstEnd V) X ∨ disj X (firstEnd V) := by
  have hb := first hv
  rcases h.compatible _ hb X hx with hs|hs|hd|hc
  · exact .inl hs
  · exact .inl ((first_spec hv).2 _ hx hs)
  · exact .inr (disj_symm hd)
  have hs : sub (diff A X) (firstEnd V) := by
    intro i hi
    simp [diff] at hi
    have hi' := hi.1
    rw [←hc] at hi'
    simpa [cup,hi.2] using hi'
  exact .inr (disj_symm (fun i hi => diff_disjoint A X i ((first_spec hv).2 _
    (h.flip _ hx) hs i hi)))

theorem last_side (hx : X ∈ V) (hd : disj X (firstEnd V)) :
    sub (lastEnd V) X := by
  obtain ⟨hm,hn⟩ := h.last hv
  rcases h.compatible _ hm X hx with hs|hs|he|hc
  · exact hs
  · exact (first_spec (h.far_live hv)).2 _ (farEnds_iff.mpr ⟨hx,hd⟩) hs
  · exact False.elim (h.no_branch _ hm _ hx _ (first hv) he hn hd)
  · obtain ⟨i,hi⟩ := h.live _ (first hv)
    have hh := h.below _ (first hv) i hi
    rw [←hc] at hh
    simp [cup,disj_symm hn i hi,disj_symm hd i hi] at hh

theorem oriented (hx : X ∈ V) :
    (sub (firstEnd V) X ∧ sub (lastEnd V) (diff A X)) ∨
    (sub (firstEnd V) (diff A X) ∧ sub (lastEnd V) X) := by
  rcases h.first_side hv hx with hs|hd
  · refine .inl ⟨hs,h.last_side hv (h.flip _ hx) ?_⟩
    exact fun i hi => Bool.eq_false_iff.mpr fun hh =>
      Bool.noConfusion ((diff_disjoint A X i hi).symm.trans (hs i hh))
  · refine .inr ⟨?_,h.last_side hv hx hd⟩
    intro i hi
    simp [diff,h.below _ (first hv) i hi,disj_symm hd i hi]

end LineSplits
end ConstrainedForest.Strata

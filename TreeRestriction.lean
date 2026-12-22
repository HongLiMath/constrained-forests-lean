import SubFrame
/-! A connected subgraph inherits every internal edge and the oriented fundamental split on its vertices. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable [DecidableEq α] {U : List α}
theorem shore_first (h : Tree V T) (_he : e ∈ T) : shore V T e e.1=true :=
  (sprout_spec h.unique (h.support.mono (T:=T.erase e)
    fun _ hi => List.mem_of_mem_erase hi) e.1).grows _ (by simp)
theorem shore_last (h : Tree V T) (he : e ∈ T) : shore V T e e.2=false :=
  Bool.eq_false_iff.mpr fun hh => (h.fundamental he).crosses ((shore_first h he).trans hh.symm)

omit [DecidableEq α] in
theorem Bridge.restrictTo (h : Bridge T e X) (hs : InSet T G) (he : e ∈ G) : Bridge G e X :=
  ⟨he,h.crosses,fun _ hi => h.others _ (hs _ hi)⟩

omit [DecidableEq α] in
theorem Bridge.constant_off (h : Bridge T e X) (hs : InSet T G) (hc : Connected U G)
    (hn : e ∉ G) : Constant U X :=
  hc _ (fun i hi => h.others _ (hs _ hi) (by rintro rfl;contradiction))

namespace Tree
variable (h : Tree V T)
include h

theorem induced_mem (he : e ∈ T) (hs : InSet T G) (hc : Connected U G)
    (hx : e.1 ∈ U) (hy : e.2 ∈ U) : e ∈ G :=
  Classical.byContradiction fun hn =>
    (h.fundamental he).crosses ((h.fundamental he).constant_off hs hc hn _ hx _ hy)

theorem induced_shore (hg : Tree U G) (hs : InSet T G) (he : e ∈ G) (hx : x ∈ U) :
    shore U G e x=shore V T e x := by
  have hh := (hg.fundamental he).agree ((h.fundamental (hs _ he)).restrictTo hs he)
    hg.connected (hg.support _ he).1 hx
  rw [shore_first hg he,shore_first h (hs _ he)] at hh
  cases h1 : shore U G e x <;> cases h2 : shore V T e x <;> simp_all

end Tree
end ConstrainedForest.FG

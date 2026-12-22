import WidthCases
/-! Augment the tree to minimum width two by doubling only the unresolved bridge cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def bridges [DecidableEq α] (T S : Graph α) :=
  T.filter (fun e => decide (width S (shore V T e)=0))
def secure [DecidableEq α] (T S : Graph α) := (T++bridges V T S)++(S++S)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

open Circular

theorem Supported.append (h : Supported V G) (k : Supported V S) : Supported V (G++S) :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (k i)
theorem double_all (h : Tree V T) : Thick V (T++T) := by
  refine ⟨h.support.append h.support,fun A hA => h.connected A (stable_iff.mpr ?_)⟩
  rw [width_append] at hA
  omega

theorem Concordant_width (hh : Concordant V X Y) (hs : Supported V G) :
    width G X=width G Y := by
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [straddles_eq,straddles_eq]
  exact hh _ (hs _ hi).1 _ (hs _ hi).2

variable [DecidableEq α]
namespace Tree
variable (h : Tree V T) (hs : Supported V S)
include h hs

theorem unresolved (hb : Bridge T e X) (hx : Stable S X) : e ∈ bridges V T S := by
  have hu : Concordant V X (shore V T e) :=
    fun _ ha _ hb' => hb.agree (h.fundamental hb.edge) h.connected ha hb'
  exact List.mem_filter.mpr ⟨hb.edge,decide_eq_true (stable_iff.mp (same_stable hu hs hx))⟩

theorem protected_graph : Thick V (secure V T S) := by
  have hp : Supported V (bridges V T S) := h.support.mono fun _ hi => (List.mem_filter.mp hi).1
  refine ⟨(h.support.append hp).append (hs.append hs),fun A hA => ?_⟩
  simp only [secure,width_append] at hA
  by_cases hi : width T A=0
  · exact h.connected A (stable_iff.mpr hi)
  have hh : width T A=1 := by omega
  have hh' : width S A=0 := by omega
  obtain ⟨i,he⟩ := one_edge hh
  have hu := h.unresolved hs he (stable_iff.mpr hh')
  have hz : width (bridges V T S) A=0 := by omega
  exact False.elim (he.crosses (stable_iff.mpr hz i hu))

omit hs in
theorem washed (he : e ∈ bridges V T S) (hb : Bridge T e X) (hs : Supported V S) :
    Stable S X := by
  have hv : Concordant V (shore V T e) X :=
    fun _ ha _ hc => (h.fundamental hb.edge).agree hb h.connected ha hc
  exact same_stable hv hs (stable_iff.mpr (of_decide_eq_true (List.mem_filter.mp he).2))

end Tree
end ConstrainedForest.FG

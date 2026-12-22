import NarrowCover
import GraphDegree
/-! Fundamental shores computed by search after removing one edge. Two labels determine a parity cut. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def shore [DecidableEq α] (T : Graph α) (e : Edge α) : BSet α :=
  (sprout V (T.erase e) e.1).1
def mixCut (A B : BSet α) : BSet α := fun v => A v != B v

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

open Circular
theorem straddles_eq : straddles X e=true ↔ X e.1 ≠ X e.2 := by simp [straddles]
theorem straddles_mix (X Y : BSet α) (e : Edge α) :
    straddles (mixCut X Y) e=(straddles X e != straddles Y e) := by
  unfold straddles mixCut
  cases X e.1 <;> cases X e.2 <;> cases Y e.1 <;> cases Y e.2 <;> rfl

theorem Connected.agree (h : Connected V T) (ha : ∀ e ∈ T, straddles X e = straddles Y e) :
    Concordant V X Y := by
  have hs : Stable T (mixCut X Y) := by
    intro i hi
    exact (parity_eq _ _ _ _).mpr (by rw [← straddles_eq,← straddles_eq,ha _ hi])
  intro u hu v hv
  exact (parity_eq _ _ _ _).mp (h _ hs u hu v hv)

variable [DecidableEq α]
namespace Tree
variable (h : Tree V T)
include h

theorem fundamental (he : e ∈ T) : Bridge T e (shore V T e) := by
  have hs : Supported V (T.erase e) := h.support.mono fun _ hi => List.mem_of_mem_erase hi
  have ht := sprout_spec h.unique hs e.1
  refine ⟨he,?_,fun i hi hn => ht.closed _ ((List.mem_erase_of_ne hn).mpr hi)⟩
  have h1 : shore V T e e.1=true := ht.grows e.1 (by simp)
  obtain ⟨X,hX⟩ := h.bridge he
  have hu : Stable (T.erase e) X := fun _ hi =>
    hX.others _ (List.mem_of_mem_erase hi) (by
      intro hh; subst_vars; exact h.no_repetition he hi)
  intro he'
  have hh := ht.trace X (hu.subset ht.edges) (X e.1)
    (by intro v hv;rw [of_decide_eq_true hv]) e.2 (he'.symm.trans h1)
  exact hX.crosses hh.symm

theorem shore_cross (he : e ∈ T) (hf : f ∈ T) : straddles (shore V T e) f=true ↔ f=e :=
  straddles_eq.trans ((h.fundamental he).only hf)

theorem width_one (he : e ∈ T) : width T (shore V T e)=1 := by
  apply rat_card_eq
  rw [width_cast,rs_single h.distinct he (fun i hi hn => by
    simp [Bool.eq_false_iff.mpr (mt (h.shore_cross he hi).mp hn)])]
  simp [(h.shore_cross he he).mpr rfl]

omit h [DecidableEq α] in
theorem occurs (he : e ∈ T) (hx : X e.1 ≠ X e.2) (hc : width T X=1) :
    Bridge T e X := by
  have ha : e ∈ T.filter (straddles X) := List.mem_filter.mpr ⟨he,straddles_eq.mpr hx⟩
  obtain ⟨a,hh⟩ := List.length_eq_one_iff.mp hc
  rw [hh,List.mem_singleton] at ha
  refine ⟨he,hx,?_⟩
  intro i hi hn
  apply Classical.byContradiction
  intro h'
  have h1 : i ∈ T.filter (straddles X) := List.mem_filter.mpr ⟨hi,straddles_eq.mpr h'⟩
  rw [hh,List.mem_singleton] at h1
  exact hn (h1.trans ha.symm)
end Tree
end ConstrainedForest.FG

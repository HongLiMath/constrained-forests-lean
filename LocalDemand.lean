import ColorChain
/-! Restriction to a zero set and invariance of localized demand under reversal of the shore. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {Z : BSet α} {d : BSet α → Bool} {i j k a : Edge α}

namespace LocalDemand
open Circular

theorem restrict {A : BSet α} (p : Proper d) (hz : d A=false)
    (ha : ∀ x, A x=true → x ∈ V) :
    LocalDemand V (fun S => d (cap A S)) := by
  refine ⟨p.restrict hz,?_⟩
  intro X Y he
  apply congrArg d
  funext v
  cases h : A v
  · simp [cap,h]
  · simp [cap,h,he v (ha v h)]

variable (p : LocalDemand V d)
include p

theorem agree (h : Concordant V X Y) : d X=d Y := by
  by_cases ha : ∃ a ∈ V, X a≠Y a
  · obtain ⟨a,ha,he⟩ := ha
    rw [← p.symm Y]
    apply p.localize
    intro i hi
    have hh := h a ha i hi
    unfold compl
    cases h1 : X a <;> cases h2 : Y a <;> cases h3 : X i <;> cases h4 : Y i <;>
      simp_all
  · exact p.localize _ _ fun _ hi => Classical.byContradiction fun he => ha ⟨_,hi,he⟩

theorem zero (h : Constant V X) : d X=false := by
  have hh : Concordant V X nil := by
    intro a ha b hb
    simp [h a ha b hb,nil]
  exact (p.agree hh).trans p.toProper.empty

theorem two [DecidableEq α] (X Y : BSet α) (v : α) :
    d (mixCut X Y) = d (mixCut (rooted V v X) (rooted V v Y)) := by
  apply p.agree
  intro a ha b hb
  rw [← straddles_eq (e:=(a,b)),← straddles_eq (e:=(a,b)),
    straddles_mix,straddles_mix]
  have he (Z : BSet α) : straddles (rooted V v Z) (a,b)=straddles Z (a,b) := by
    simp only [straddles,rooted_on ha,rooted_on hb]
    cases Z a <;> cases Z b <;> cases Z v <;> rfl
  rw [he,he]
end LocalDemand
end ConstrainedForest.FG

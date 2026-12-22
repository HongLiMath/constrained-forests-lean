import CoreProjection
/-! Peel a side at an articulation vertex while retaining a specified intact subgraph. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

variable {X : BSet α}
def oneSide (V : List α) (w : α) (X : BSet α) (t : Bool) :=
  V.filter fun a => decide (a=w) || decide (X a=t)
def retractAt (w : α) (X : BSet α) (t : Bool) (a : α) := if X a=t then a else w

theorem side_iff {t : Bool} : x ∈ oneSide V w X t ↔ x ∈ V ∧ (x=w ∨ X x=t) := by
  simp [oneSide]

theorem side_projection (hd : V.Nodup) (hw : w ∈ V) (hx : Coherent (without V w) G X)
    (t : Bool) : Projection V G (oneSide V w X t) (retractAt w X t) := by
  refine ⟨Subfamily.filtered hd _,?_,?_,?_⟩
  · intro a ha
    apply side_iff.mpr
    rw [retractAt]
    split
    next he => exact ⟨ha,.inr he⟩
    next => exact ⟨hw,.inl rfl⟩
  · intro a ha
    rcases (side_iff.mp ha).2 with rfl|he
    · simp [retractAt]
    · exact if_pos he
  · intro a ha b hb he hn
    refine side_iff.mpr ⟨ha,Classical.or_iff_not_imp_left.mpr fun haw => ?_⟩
    by_cases hbw : b=w
    · subst b
      by_cases ht : X a=t
      · exact ht
      · exact False.elim (hn (by simp [retractAt,ht]))
    have ht := hx a (mem_without.mpr ⟨ha,haw⟩) b (mem_without.mpr ⟨hb,hbw⟩) he
    by_cases hu : X b=t
    · exact ht.trans hu
    · exact False.elim (hn (by simp [retractAt,ht,hu]))

theorem Intact.keep_side (h : Intact U G) (hi : Subfamily V U)
    (hx : Coherent (without V w) G X) (ha : a ∈ U) (hn : a ≠ w) :
    Subfamily (oneSide V w X (X a)) U := by
  have hs : Joins (without U w) G := by
    by_cases hw : w ∈ U
    · exact h.delete _ hw
    · apply h.joins.same_nodes
      · exact fun _ hv => (mem_without.mp hv).1
      · exact fun _ hv => mem_without.mpr ⟨hv,fun he => hw (he ▸ hv)⟩
  have he : InSet (without V w) (without U w) :=
    fun _ hv => mem_without.mpr ⟨hi.incl _ (mem_without.mp hv).1,(mem_without.mp hv).2⟩
  refine ⟨h.unique,fun x hX => side_iff.mpr ⟨hi.incl _ hX,?_⟩⟩
  exact Classical.or_iff_not_imp_left.mpr fun hw =>
    hs _ (hx.restrict he) _ (mem_without.mpr ⟨hX,hw⟩) _ (mem_without.mpr ⟨ha,hn⟩)
end ConstrainedForest.FG

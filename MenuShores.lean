import DoubleBridges
/-! Quadratic list sufficient to describe every split cutting one or two tree edges. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def shoreMenu [DecidableEq α] (T : Graph α) :=
  let L := T.map (shore V T)
  L ++ L.flatMap (fun X => L.map (mixCut X))

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

open Circular
variable [DecidableEq α]

theorem Tree.in_menu (h : Tree V T) (h1 : 1 ≤ width T X) (h2 : width T X ≤ 2) :
    ∃ Y ∈ shoreMenu V T, Concordant V X Y := by
  by_cases hh : width T X=1
  · obtain ⟨i,hi⟩ := one_edge hh
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hi.edge,rfl⟩)),
      fun _ ha _ hb => hi.agree (h.fundamental hi.edge) h.connected ha hb⟩
  · obtain ⟨i,j,hij⟩ := FG.two_edges h.distinct (X:=X) (by omega)
    have h3 : shore V T i ∈ T.map (shore V T) := List.mem_map.mpr ⟨i,hij.fst,rfl⟩
    have h4 : shore V T j ∈ T.map (shore V T) := List.mem_map.mpr ⟨j,hij.snd,rfl⟩
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,h3,List.mem_map.mpr ⟨_,h4,rfl⟩⟩)),hij.rep h⟩

theorem Tree.bridge_decomposition (h : Tree V T) (hs : Supported V S)
    (hx : width T X=2) (hm : Stable S X) (hg : 2 < width (secure V T S) X) :
    ∃ A, Stable S A ∧ Stable S (mixCut X A) ∧ width T A=1 ∧ width T (mixCut X A)=1 := by
  simp only [secure,width_append,hx,stable_iff.mp hm] at hg
  have hp : ¬ Stable (bridges V T S) X := fun h => by have := stable_iff.mp h;omega
  obtain ⟨e,he,hc⟩ : ∃ i ∈ bridges V T S, X i.1 ≠ X i.2 :=
    Classical.byContradiction fun no => hp fun _ hi => Classical.byContradiction
      fun hn => no ⟨_,hi,hn⟩
  have ht : e ∈ T := (List.mem_filter.mp he).1
  have ha := h.fundamental ht
  have hz := h.washed he ha hs
  have hy : Stable S (mixCut X (shore V T e)) := by
    intro i hi
    rw [mixCut,mixCut,hm i hi,hz i hi]
  refine ⟨_,hz,hy,h.width_one ht,?_⟩
  obtain ⟨a,b,hab⟩ := FG.two_edges h.distinct hx
  have ho : ∃ j, Bridge T j (mixCut X (shore V T e)) := by
    rcases (hab.exactly e ht).mp hc with rfl|rfl
    · exact ⟨_,hab.switch ha⟩
    · exact ⟨_,hab.symm.switch ha⟩
  obtain ⟨j,hj⟩ := ho
  have hv : Concordant V (mixCut X (shore V T e)) (shore V T j) :=
    fun _ hu _ hv => hj.agree (h.fundamental hj.edge) h.connected hu hv
  exact (Concordant_width hv h.support).trans (h.width_one hj.edge)
end ConstrainedForest.FG

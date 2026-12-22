import TreeBlock
/-! Restrict the assembled tree to any block using only its descendant choices. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {F : Branch n → Graph (Fin n)} {D : Book n} {keep : Mask n → Bool}

abbrev Joined (u : Table n) (P : Mask n) (L : Book n) (F : Branch n → Graph (Fin n)) :=
  Layout (ZeroOn u) (fun q => ¬ ZeroOn u q.top ∧ Connector q (F q)) P L

def withinTree (u : Table n) (L : Book n) (F : Branch n → Graph (Fin n)) (B : Mask n) :=
  frame u B (rebuild L B) F

namespace Joined
variable (h : Joined u P L F)
include h

theorem global : FG.Tree (verts P) (frame u P L F) :=
  h.frame_tree (fun _ hq => (h.member _ hq).2.2.1) (fun _ hq => (h.member _ hq).2.2.2)
theorem guide : Guide u L := by
  refine ⟨fun _ hq _ hr => h.top_inj hq hr,?_⟩
  intro A ha q hq he
  exact (h.member _ hq).2.2.1 (he ▸ ha)

theorem part (ha : IsBlock P L A) :
    Joined u A (rebuild L A) F ∧ InSet L (rebuild L A) ∧
      (∀ r ∈ L, sub r.top A → r ∈ rebuild L A) := by
  obtain ⟨D,hd,hi,he⟩ := h.find_block ha
  have hu : rebuild L A=D := hd.trace_table h.guide.absent h.guide.distinct hi (card_le_n A)
  rw [hu]
  exact ⟨hd,hi,he⟩

theorem within (ha : IsBlock P L A) : FG.Tree (verts A) (withinTree u L F A) :=
  (h.part ha).1.global

theorem under (ha : IsBlock P L A) :
    InSet (frame u P L F) (withinTree u L F A) := by
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · rcases ha with rfl|⟨q,hq,hA⟩
    · exact List.mem_append.mpr (.inl hi)
    · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,hq,List.mem_append.mpr
        (.inr (List.mem_flatMap.mpr ⟨_,hA,hi⟩))⟩))
  · obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp hi
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,(h.part ha).2.1 q hq,he⟩))

theorem has (ha : IsBlock P L A) (hq : q ∈ L) (hs : sub q.top A) (hi : i ∈ F q) :
    i ∈ withinTree u L F A := frame_has ((h.part ha).2.2 _ hq hs) hi _ _

theorem whole : withinTree u L F P=frame u P L F := by
  have he : rebuild L P=L := h.trace_table h.guide.absent h.guide.distinct
    (fun _ hi => hi) (card_le_n _)
  rw [withinTree,he]

end Joined
end ConstrainedForest.Strata

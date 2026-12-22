import PendantCut
/-! A prescribed shape joins two induced spanning trees by a single first edge. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

def localSpan (U : List α) (G : Graph α) := spanning U (induced U G)
def shape (V : List α) (G : Graph α) (U : List α) :=
  (crossList V G U).take 1 ++ (localSpan U G ++ localSpan (removePath V U) G)

theorem Joins.span (h : Joins U G) (hd : U.Nodup) (hn : 0 < U.length) :
    Tree U (localSpan U G) ∧ InSet G (localSpan U G) := by
  have hc : Connected U (induced U G) := by
    intro X hx
    exact h X fun a ha b hb he => (induced_adj.mpr ⟨ha,hb,he⟩).equal hx
  obtain ⟨ht,hi⟩ := hc.spanning_tree hd (induced_support U G) (List.ne_nil_of_length_pos hn)
  exact ⟨ht,fun _ he => (List.mem_filter.mp (hi.incl _ he)).1⟩

namespace Pendant
variable (h : Pendant V G U)
include h
theorem near_tree : Tree U (localSpan U G) :=
  (h.front.span h.small.unique h.live).1
theorem far_tree : Tree (removePath V U) (localSpan (removePath V U) G) :=
  (h.back.span (remove_sub h.unique U).unique h.rest_pos).1

theorem shape_size : (shape V G U).length + 1 = V.length := by
  obtain ⟨a,_,b,_,_,he⟩ := h.edge
  have hh := remove_length h.unique h.small
  have h1 := h.near_tree.size
  have h2 := h.far_tree.size
  rw [shape,he,List.length_append,List.length_append,List.length_singleton]
  omega

theorem shape_edge (e : Edge α) (he : e ∈ shape V G U) : Adj G e.1 e.2 := by
  obtain ⟨a,_,b,_,hh,ht⟩ := h.edge
  rw [shape,ht,List.singleton_append] at he
  rcases List.mem_cons.mp he with rfl|hr
  · exact hh
  rcases List.mem_append.mp hr with h1|h2
  · exact .inl ((h.front.span h.small.unique h.live).2 _ h1)
  · exact .inl ((h.back.span (remove_sub h.unique U).unique h.rest_pos).2 _ h2)

theorem after_edge : (shape V G U).tail = localSpan U G ++ localSpan (removePath V U) G := by
  obtain ⟨a,_,b,_,_,he⟩ := h.edge
  rw [shape,he,List.singleton_append,List.tail_cons]
end Pendant
end ConstrainedForest.FG

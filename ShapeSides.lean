import PendantShape
/-! Connectivity of the full prescribed tree and both sides after deleting the first edge. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

namespace Pendant
variable (h : Pendant V G U)
include h
theorem shape_joined : Joins V (shape V G U) := by
  obtain ⟨a,ha,b,hb,_,he⟩ := h.edge
  rw [shape,he,List.singleton_append]
  intro X hx x hx' y hy'
  have h1 := h.near_tree
  have h2 := h.far_tree
  have hi := (remove_sub h.unique U).incl
  have hh := hx a (h.small.incl _ ha) b (hi _ hb) (.inl List.mem_cons_self)
  have hc : ∀ z ∈ V, X z = X a := by
    intro z hz
    by_cases hm : z ∈ U
    · exact h1.connected X (fun e h' => hx _ (h.small.incl _ (h1.support _ h').1)
        _ (h.small.incl _ (h1.support _ h').2)
        (.inl (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h'))))) z hm a ha
    · exact (h2.connected X (fun e h' => hx _ (hi _ (h2.support _ h').1)
        _ (hi _ (h2.support _ h').2)
        (.inl (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h'))))) z
          (mem_removePath.mpr ⟨hz,hm⟩) b hb).trans hh.symm
  exact (hc _ hx').trans (hc _ hy').symm

theorem tail_front : Joins U (shape V G U).tail := by
  rw [h.after_edge]
  exact (h.near_tree.connected.joins h.near_tree.support).add_edges
    (fun _ _ _ _ he => he.mono (fun _ hr => List.mem_append.mpr (.inl hr)))

theorem tail_back : Joins (removePath V U) (shape V G U).tail := by
  rw [h.after_edge]
  exact (h.far_tree.connected.joins h.far_tree.support).add_edges
    (fun _ _ _ _ he => he.mono (fun _ hr => List.mem_append.mpr (.inr hr)))

theorem grouping : Grouping V [leftover V [U],U] := by
  have hp := (Pieces.empty V).prepend h.small
    (List.exists_mem_of_ne_nil U (List.ne_nil_of_length_pos h.live)) (by simp)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h.rest_pos)
  exact hp.finish h.unique (a:=x) (by simpa [leftover,removePath] using hx)
end Pendant
end ConstrainedForest.FG

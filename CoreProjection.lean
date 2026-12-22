import EscapeFour
/-! Each discarded region attaches to a single surviving vertex of a graph block. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}
variable {f g : α → α}

structure Projection (V : List α) (G : Graph α) (C : List α) (f : α → α) : Prop where
  inside : Subfamily V C
  maps : ∀ x ∈ V, f x ∈ C
  fixes : ∀ x ∈ C, f x=x
  exits : ∀ x ∈ V, ∀ y ∈ V, Adj G x y → f x ≠ f y → x ∈ C

omit [DecidableEq α] in
theorem Projection.self (hd : V.Nodup) (G : Graph α) : Projection V G V id :=
  ⟨⟨hd,fun _ hx => hx⟩,fun _ hx => hx,fun _ _ => rfl,fun _ hx _ _ _ _ => hx⟩

namespace Projection
variable (h : Projection V G C f)
include h
omit [DecidableEq α] in
theorem maps_edge (hx : x ∈ V) (hy : y ∈ V) (he : Adj G x y) (hn : f x ≠ f y) :
    Adj G (f x) (f y) := by
  rw [h.fixes _ (h.exits _ hx _ hy he hn),h.fixes _ (h.exits _ hy _ hx he.symm (Ne.symm hn))]
  exact he

omit [DecidableEq α] in
theorem compose (k : Projection C G U g) : Projection V G U (g ∘ f) := by
  refine ⟨h.inside.trans k.inside,fun _ hx => k.maps _ (h.maps _ hx),?_,?_⟩
  · intro x hx
    exact (congrArg g (h.fixes _ (k.inside.incl _ hx))).trans (k.fixes x hx)
  · intro x hx y hy he hn
    have ht : f x ≠ f y := fun hh => hn (congrArg g hh)
    have hu := k.exits _ (h.maps _ hx) _ (h.maps _ hy) (h.maps_edge hx hy he ht) hn
    rwa [h.fixes _ (h.exits _ hx _ hy he ht)] at hu

omit [DecidableEq α] in
theorem joins (hj : Joins V G) : Joins C G := by
  intro X hh x hx y hy
  have hc : Coherent V G (fun a => X (f a)) := by
    intro a ha b hb he
    by_cases hn : f a=f b
    · exact congrArg X hn
    · exact hh _ (h.maps _ ha) _ (h.maps _ hb) (h.maps_edge ha hb he hn)
  have he := hj _ hc x (h.inside.incl _ hx) y (h.inside.incl _ hy)
  simpa only [h.fixes _ hx,h.fixes _ hy] using he
end Projection
end ConstrainedForest.FG

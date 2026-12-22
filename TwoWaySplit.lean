import RichCore
/-! A disconnected induced graph admits an explicit nonempty two-way split. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

structure Separation (V : List α) (G : FG.Graph α) (U W : List α) : Prop where
  wholeSet : Subfamily V (U++W)
  covers : InSet (U++W) V
  a : ∃ x, x ∈ U
  b : ∃ y, y ∈ W
  missing : ∀ x ∈ U, ∀ y ∈ W, ¬Adj G x y

namespace Separation
variable (p : Separation V G U W)
include p
theorem left : Subfamily V U :=
  ⟨(List.nodup_append.mp p.wholeSet.unique).1,fun _ hx =>
    p.wholeSet.incl _ (List.mem_append.mpr (.inl hx))⟩
theorem right : Subfamily V W :=
  ⟨(List.nodup_append.mp p.wholeSet.unique).2.1,fun _ hx =>
    p.wholeSet.incl _ (List.mem_append.mpr (.inr hx))⟩
theorem lengths (hd : V.Nodup) : U.length+W.length=V.length := by
  rw [←List.length_append]
  exact Nat.le_antisymm p.wholeSet.size (length_included hd p.covers)
theorem smaller : U.length < V.length ∧ W.length < V.length := by
  have hh := p.wholeSet.size
  rw [List.length_append] at hh
  obtain ⟨x,hx⟩ := p.a
  obtain ⟨y,hy⟩ := p.b
  have := List.length_pos_of_mem hx
  have := List.length_pos_of_mem hy
  omega
theorem equiv (x : α) : x ∈ V ↔ x ∈ U++W := ⟨p.covers _, p.wholeSet.incl _⟩
end Separation

def splitLeft (X : BSet α) (V : List α) := V.filter X
def splitRight (X : BSet α) (V : List α) := V.filter (fun x => !(X x))

theorem separation {X : BSet α} (hd : V.Nodup) (h : Coherent V G X)
    (ha : ∃ x ∈ V, X x=true) (hb : ∃ y ∈ V, X y=false) :
    Separation V G (splitLeft X V) (splitRight X V) := by
  refine ⟨⟨List.nodup_append.mpr ⟨hd.sublist List.filter_sublist,
    hd.sublist List.filter_sublist,?_⟩,?_⟩,?_,?_,?_,?_⟩
  · simp [splitLeft,splitRight]; grind
  · intro x hx
    simp [splitLeft,splitRight] at hx
    grind
  · intro x hx
    simp [splitLeft,splitRight,hx]
  · simpa [splitLeft] using ha
  · simpa [splitRight] using hb
  · intro x hx y hy he
    obtain ⟨hx',h1⟩ := List.mem_filter.mp hx
    obtain ⟨hy',h2⟩ := List.mem_filter.mp hy
    have h3 := h x hx' y hy' he
    simp [←h3,h1] at h2
end ConstrainedForest.Cuts

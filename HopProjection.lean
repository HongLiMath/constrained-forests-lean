import ShortWalks
/-! For a chosen walk, its private cut separates an anchor from a point in the child that agrees on all other private cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

open FG
variable {x y z : Fin n} {G : Graph (Fin n)} {i : Edge (Fin n)}
    {α : Type} {Q : List α} {X : α → Mask n}


def hopHits (X : α → Mask n) (i : α) (w : Hop n) := w.cuts (X i)
def keepHops (d : Table n) (r : Branch n) (A : Mask n) (X : α → Mask n) (Q : List α) :=
  ShortCover.choose Q (hopHits X) (options d r A)
structure Projection (r : Branch n) (A : Mask n) (G : Graph (Fin n))
    (X : α → Mask n) (Q : List α) : Prop where
  outer : ∀ z, r.top z=true → A z=false →
    ∃ y ∈ anchors G A, ∀ i ∈ Q, X i y=X i z

namespace Projection
variable (h : Projection r A G X Q) {w : Hop n} {d : Table n} {q₀ : α}
include h
theorem inward (hx : r.top x=true) : ∃ y, A y=true ∧ ∀ i ∈ Q, X i y=X i x := by
  cases ha : A x with
  | true => exact ⟨_,ha,fun _ _ => rfl⟩
  | false =>
    obtain ⟨y,hy,he⟩ := h.outer _ hx ha
    exact ⟨_,(List.mem_filter.mp hy).2,he⟩

theorem exclusive (hw : w ∈ options d r A) (hq : q₀ ∈ Q)
    (he : hopHits X q₀ w=true) :
    ∃ y ∈ anchors G A, ∃ x, A x=true ∧ X q₀ x≠X q₀ y ∧
      ∀ i ∈ Q, hopHits X i w=false → X i x=X i y := by
  obtain ⟨hf,hv,hl,hn,_⟩ := options_iff.mp hw
  obtain ⟨y,hy,hh⟩ := h.outer _ hl hn
  refine ⟨_,hy,?_⟩
  by_cases heq : X q₀ w.via=X q₀ w.last
  · obtain ⟨x,hx,hg⟩ := h.inward hf
    refine ⟨x,hx,?_,?_⟩
    · rw [hg _ hq,hh _ hq]
      intro hc
      have ht := (w.misses _).mpr (show w.stays (X q₀) from ⟨hc.trans heq.symm,heq⟩)
      exact Bool.noConfusion (ht.symm.trans he)
    intro i hi hu
    obtain ⟨h1,h2⟩ := (w.misses (X i)).mp hu
    exact (hg _ hi).trans (h1.trans (h2.trans (hh _ hi).symm))
  obtain ⟨x,hx,hg⟩ := h.inward hv
  refine ⟨x,hx,?_,?_⟩
  · rw [hg _ hq,hh _ hq]
    exact heq
  intro i hi hu
  exact (hg _ hi).trans (((w.misses (X i)).mp hu).2.trans (hh _ hi).symm)
end Projection
end ConstrainedForest.Strata

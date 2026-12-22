import UniqueCharges
/-! Disjoint portions of a laminar family that contain an attachment point can be paid for by that point. -/
set_option autoImplicit false
namespace ConstrainedForest.ShortCover
open BSet
variable {α : Type} {n : Nat} {X Y Z : List α} {i j k : α} {G : List (Fin n)}
    {R : α → BSet (Fin n)} {x y : Fin n}


def Cell (X : List α) (R : α → BSet (Fin n)) (i : α) (x : Fin n) :=
  R i x=true ∧ ∀ j ∈ X, j≠i → sub (R j) (R i) → R j x=false
def Paid (X : List α) (R : α → BSet (Fin n)) (G : List (Fin n)) (i : α) :=
  ∃ x ∈ G, Cell X R i x

structure Separated (X : List α) (R : α → BSet (Fin n)) (G : List (Fin n)) : Prop where
  unique : X.Nodup
  order : ∀ i ∈ X, ∀ j ∈ X, sub (R i) (R j) ∨ sub (R j) (R i) ∨ disj (R i) (R j)
  separate : ∀ i ∈ X, ∃ y ∈ G, ∃ x, R i x≠R i y ∧
    ∀ j ∈ X, j≠i → R j x=R j y

namespace Separated
variable (h : Separated X R G)
include h
theorem restrict (hs : InSet X Y) (hd : Y.Nodup) : Separated Y R G := by
  refine ⟨hd,fun i hi j hj => h.order i (hs _ hi) j (hs _ hj),?_⟩
  intro i hi
  obtain ⟨y,hy,x,he,hc⟩ := h.separate _ (hs _ hi)
  exact ⟨y,hy,x,he,fun j hj => hc j (hs _ hj)⟩

theorem cells_unique (hi : i ∈ X) (hj : j ∈ X) (ha : Cell X R i x) (hb : Cell X R j x) : i=j := by
  apply Classical.byContradiction
  intro hn
  rcases h.order _ hi _ hj with hs|hs|hd
  · exact Bool.noConfusion ((hb.2 _ hi hn hs).symm.trans ha.1)
  · exact Bool.noConfusion ((ha.2 _ hj (Ne.symm hn) hs).symm.trans hb.1)
  exact Bool.noConfusion ((hd x ha.1).symm.trans hb.1)

theorem paid_count (hy : Y.Nodup) (hs : InSet X Y) (hp : ∀ i ∈ Y, Paid X R G i) :
    (Y.length:Rat) ≤ (G.length:Rat) :=
  witness_size (Cell X R) hy hp (fun _ hi _ hj _ _ =>
    h.cells_unique (hs _ hi) (hs _ hj))

theorem cell_out (hi : i ∈ X) (hn : ¬Paid X R G i) :
    ∃ y ∈ G, ∃ x, R i x=true ∧ R i y=false ∧ ∀ j ∈ X, j≠i → R j x=R j y := by
  obtain ⟨y,hy,x,he,hc⟩ := h.separate _ hi
  cases hv : R i y with
  | false => exact ⟨_,hy,x,by cases hx : R i x <;> grind,hv,hc⟩
  | true =>
    apply False.elim
    refine hn ⟨_,hy,hv,?_⟩
    intro j hj hd hs
    exact Bool.eq_false_iff.mpr fun hh =>
      he ((hs x ((hc _ hj hd).trans hh)).trans hv.symm)
end Separated
end ConstrainedForest.ShortCover

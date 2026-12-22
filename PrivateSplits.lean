import HopProjection
/-! Private labels on different walks form a separated laminar family after any consistent choice of orientation. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

open FG
variable {x y z : Fin n} {G : Graph (Fin n)} {i : Edge (Fin n)}
    {α : Type} {Q : List α} {X : α → Mask n}


namespace Projection
variable (h : Projection r A G X Q) {w : Hop n} {d : Table n}
    {F : α → Mask n} {κ : Hop n → α}

def Private (X : α → Mask n) (Q : List α) (Y : List (Hop n)) (κ : Hop n → α) :=
  ∀ w ∈ Y, κ w ∈ Q ∧ hopHits X (κ w) w=true ∧
    ∀ v ∈ Y, v≠w → hopHits X (κ w) v=false

theorem witnesses (d : Table n) (r : Branch n) (A : Mask n)
    (X : α → Mask n) (Q : List α) (a : α) :
    ∃ κ, Private X Q (keepHops d r A X Q) κ := by
  let Y := keepHops d r A X Q
  have ht (w : Hop n) (hw : w ∈ Y) :
      ∃ i ∈ Q, hopHits X i w=true ∧ ∀ v ∈ Y, v≠w → hopHits X i v=false :=
    ShortCover.private_test hw
  refine ⟨fun w => if hw : w ∈ Y then Classical.choose (ht w hw) else a,?_⟩
  intro w hw
  dsimp only
  rw [dif_pos (show w ∈ Y from hw)]
  exact Classical.choose_spec (ht w hw)

include h
theorem separates (hk : Private X Q (keepHops d r A X Q) κ)
    (hl : ∀ i ∈ Q, ∀ j ∈ Q, sub (F i) (F j) ∨ sub (F j) (F i) ∨ disj (F i) (F j))
    (hc : ∀ i ∈ Q, ∀ x, A x=true → ∀ y, A y=true → (X i x=X i y ↔ F i x=F i y)) :
    ShortCover.Separated (keepHops d r A X Q) (fun v => F (κ v)) (anchors G A) := by
  refine ⟨ShortCover.chosen.unique,
    fun v hv w hw => hl _ (hk _ hv).1 _ (hk _ hw).1,?_⟩
  intro w hw
  obtain ⟨hy,he,_⟩ := hk w hw
  obtain ⟨y,hb,x,hx,hn,hg⟩ := h.exclusive (ShortCover.chosen.incl _ hw) hy he
  have ha := (List.mem_filter.mp hb).2
  refine ⟨y,hb,x,mt (hc _ hy _ hx _ ha).mpr hn,?_⟩
  intro v hv hd
  obtain ⟨hv',_,hh⟩ := hk v hv
  exact (hc _ hv' _ hx _ ha).mp (hg _ hv' (hh _ hw (Ne.symm hd)))
end Projection
end ConstrainedForest.Strata

import BackupAnchors
/-! Every exterior endpoint can be represented by an anchor with the same vector of marked-cut labels. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

open FG
variable {x y z : Fin n} {G : Graph (Fin n)} {i : Edge (Fin n)}
    {α : Type} {Q : List α} {X : α → Mask n}


def agreesAll (Q : List α) (X : α → Mask n) (x : Fin n) : Mask n :=
  fun y => Q.all fun i => X i y == X i x

theorem agrees_iff : agreesAll Q X x y=true ↔ ∀ i ∈ Q, X i y=X i x := by
  simp [agreesAll]

theorem agrees_congr (h : ∀ i ∈ Q, X i y=X i z) :
    agreesAll Q X x y=agreesAll Q X x z := by
  apply Bool.eq_iff_iff.mpr
  rw [agrees_iff,agrees_iff]
  exact ⟨fun hx i hi => (h _ hi).symm.trans (hx _ hi),fun hx i hi => (h _ hi).trans (hx _ hi)⟩

theorem Connector.anchor_match (g : Connector r G) (hl : r.Legal)
    (ha : A ∈ r.kids) (hg : ∀ i ∈ Q, Stable G (X i))
    (hc : ∀ B ∈ r.kids, B≠A → ∀ i ∈ Q, Constant (verts B) (X i))
    (hx : r.top x=true) (hn : A x=false) :
    ∃ y ∈ anchors G A, ∀ i ∈ Q, X i y=X i x := by
  apply Classical.byContradiction
  intro ht
  let D := agreesAll Q X x
  let E := diff D A
  have hu : ∀ y ∈ anchors G A, D y=false := by
    intro y hy
    exact Bool.eq_false_iff.mpr fun h => ht ⟨y,hy,agrees_iff.mp h⟩
  have hs : Stable G E := by
    intro e he
    have heq : D e.1=D e.2 := agrees_congr (fun i hi => hg _ hi _ he)
    have h1 := fun h => hu _ (anchor_left he h)
    have h2 := fun h => hu _ (anchor_right he h)
    simp only [E,diff]
    cases h3 : A e.1 <;> cases h4 : A e.2 <;> grind
  have hv : ∀ B ∈ r.kids, Constant (verts B) E := by
    intro B hb y hy z hz
    have hy' := mem_verts.mp hy
    have hz' := mem_verts.mp hz
    by_cases he : B=A
    · subst B
      simp [E,diff,hy',hz']
    have hd : D y=D z := agrees_congr (fun i hi => hc _ hb he _ hi y hy z hz)
    simp [E,diff,hl.disjoint hb ha he y hy',hl.disjoint hb ha he z hz',hd]
  obtain ⟨y,hy⟩ := hl.live _ ha
  have he := g.bind E hs hv _ (mem_verts.mpr hx) _ (mem_verts.mpr (hl.below _ ha _ hy))
  have hd : D x=true := agrees_iff.mpr (fun _ _ => rfl)
  simp [E,diff,hy,hn,hd] at he
#print axioms Connector.anchor_match
end ConstrainedForest.Strata

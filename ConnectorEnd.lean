import SourceFrame
/-! Translate connectivity on abstract child classes to connectivity of the edge list on terminals. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {α : Type} {E : Ends n α} {xs : List α}

theorem Branch.Legal.inherit_label (h : q.Legal) {X : Mask n}
    (hx : ∀ A ∈ q.kids, Constant (verts A) X) :
    q.classes.refines (Blocks.byLabel (cap q.top X)) := by
  intro a b he
  change decide (cap q.top X a=cap q.top X b)=true
  apply decide_eq_true
  rw [q.classes_eq] at he
  have hh := (signature_iff q.kids a b).mp he
  cases ha : q.top a with
  | true =>
    obtain ⟨A,hA,ht⟩ := h.covers _ ha
    have hb := (hh A hA).symm.trans ht
    have hv := hx A hA _ (mem_verts.mpr ht) _ (mem_verts.mpr hb)
    simp [cap,ha,h.below _ hA _ hb,hv]
  | false =>
    have hb : q.top b=false := by
      apply Bool.eq_false_iff.mpr
      intro hv
      obtain ⟨B,hB,ht⟩ := h.covers _ hv
      exact Bool.noConfusion (ha.symm.trans (h.below _ hB _ ((hh B hB).trans ht)))
    simp [cap,ha,hb]

def graphEnd (E : Ends n α) (a : α) : Edge (Fin n) := (E.left a,E.right a)

theorem to_connector (hl : q.Legal) (ht : E.tree q.top q.classes xs)
    (ho : ∀ a ∈ xs, q.owns (some (E.left a)) (some (E.right a))=true) :
    Connector q (xs.map (graphEnd E)) := by
  constructor
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact ⟨mem_verts.mpr (ht.1 _ ha).1,mem_verts.mpr (ht.1 _ ha).2⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact ho a ha
  · rw [List.length_map,ht.2.2,hl.rank_eq]
  intro X hx hh
  let D := Blocks.byLabel (cap q.top X)
  have hu : One q.top D := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨a,ha,he⟩ := ht.2.1 D (hl.inherit_label hh) hn
    have hv : X (E.left a)=X (E.right a) :=
      hx _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    obtain ⟨h1,h2⟩ := ht.1 _ ha
    simp [Ends.openEdge,D,Blocks.byLabel,cap,h1,h2,hv] at he
  intro i hi j hj
  have h1 := mem_verts.mp hi
  have h2 := mem_verts.mp hj
  simpa [D,Blocks.byLabel,cap,h1,h2] using hu i j h1 h2
end ConstrainedForest.Strata

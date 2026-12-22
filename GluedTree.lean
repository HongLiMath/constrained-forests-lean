import TipStars
import WeaveBranches
/-! A local tree on contracted children and a tree inside each child give exactly one parent tree. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


structure Connector (q : Branch n) (S : Graph (Fin n)) : Prop where
  supports : Supported (verts q.top) S
  own : ∀ e ∈ S, q.owns (some e.1) (some e.2)=true
  size : (S.length:Rat)+1=q.k
  bind : ∀ X, Stable S X → (∀ A ∈ q.kids, Constant (verts A) X) → Constant (verts q.top) X

theorem connector_mass (h : Connector q S) (hl : q.Legal)
    {F : Mask n → Graph (Fin n)} (hf : ∀ A ∈ q.kids, FG.Tree (verts A) (F A)) :
    (S++q.kids.flatMap F).length+1=(verts q.top).length := by
  have hh : rs q.kids (fun A => ((F A).length:Rat)+1)=mass q.top := by
    rw [← hl.sum_mass]
    apply rs_congr
    intro A ha
    rw [← verts_mass,← (hf _ ha).size,Rat.natCast_add,Rat.natCast_ofNat]
  rw [rs_add,rs_const,Rat.mul_one] at hh
  apply rat_card_eq
  rw [List.length_append,Rat.natCast_add,Rat.natCast_add,Rat.natCast_ofNat,
    length_flat_sum,verts_mass]
  have he := h.size
  unfold Branch.k at he
  grind

theorem Connector.attach (h : Connector q S) (hl : q.Legal)
    {F : Mask n → Graph (Fin n)} (hf : ∀ A ∈ q.kids, FG.Tree (verts A) (F A)) :
    FG.Tree (verts q.top) (S++q.kids.flatMap F) := by
  refine ⟨verts_distinct _,?_,?_,connector_mass h hl hf⟩
  · intro e he
    rcases List.mem_append.mp he with he|he
    · exact h.supports _ he
    · obtain ⟨A,ha,hA⟩ := List.mem_flatMap.mp he
      obtain ⟨hx,hy⟩ := (hf _ ha).support _ hA
      exact ⟨verts_sub (hl.below _ ha) _ hx,verts_sub (hl.below _ ha) _ hy⟩
  · intro X hx
    apply h.bind _ (hx.subset fun _ hi => List.mem_append.mpr (.inl hi))
    intro A ha
    exact (hf _ ha).connected _ (hx.subset fun _ hi => List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨A,ha,hi⟩)))
end ConstrainedForest.Strata

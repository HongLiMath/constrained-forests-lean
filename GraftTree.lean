import RefineCost
/-! Attach independently refined subtrees to the original children of a local replacement. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

theorem choose_books {D : Mask n → Book n → Prop}
    (h : ∀ A ∈ V, ∃ L, D A L) : ∃ F : Mask n → Book n, ∀ A ∈ V, D A (F A) := by
  let F : Mask n → Book n := fun A => if ha : A ∈ V then Classical.choose (h A ha) else []
  refine ⟨F,fun A ha => ?_⟩
  simp only [F,dif_pos ha]
  exact Classical.choose_spec (h A ha)

theorem Layout.graft {F : Mask n → Book n} (hd : Division P V)
    (h : Layout (fun A => A ∈ V) rule B L)
    (hf : ∀ A ∈ V, Layout tip rule A (F A)) :
    ∃ R, Layout tip rule B R ∧ ∀ f : Branch n → Rat,
      rs R f = rs L f + tipMass V (fun A => rs (F A) f) B := by
  induction h with
  | @leaf A _ ha =>
    refine ⟨F A,hf A ha,?_⟩
    intro f
    rw [hd.tip_kid _ ha,rs_nil,Rat.zero_add]
  | @node q g hl hr _ ih =>
    obtain ⟨G,hG⟩ := choose_books ih
    refine ⟨_,Layout.node hl hr (fun A ha => (hG _ ha).1),?_⟩
    intro f
    rw [rs_cons,rs_cons,rs_flat,rs_flat]
    have he : rs q.kids (fun A => rs (G A) f) =
        rs q.kids (fun A => rs (g A) f + tipMass V (fun D => rs (F D) f) A) :=
      rs_congr fun A ha => (hG A ha).2 f
    rw [he,rs_add,hl.tip_split,Rat.add_assoc]
end ConstrainedForest.Strata

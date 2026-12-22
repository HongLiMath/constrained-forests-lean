import ExactRows
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.Instance
open BSet
/-! The actual three-part partition is a special case of the packing
row. This also proves equivalence of the two full relaxations on the
unit box. -/
variable {I : Instance}

theorem partition_packing (A B : I.Cut) (hd : disj A B) (ha : I.f A=true)
    (hb : I.f B=true) (hc : I.f (compl (cup A B))=true) :
    ∃ P : I.Packing 3, P.triple = I.partitionRow A B := by
  let C := compl (cup A B)
  let part := fun i : Fin 3 => if i=0 then A else if i=1 then B else C
  have idx : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by intro i; omega
  have req : ∀ i, I.f (part i)=true := by
    intro i
    unfold part
    split
    · exact ha
    split
    · exact hb
    exact hc
  have uniq : ∀ i j v, part i v=true → part j v=true → i=j := by
    intro i j v
    have ds := hd v
    rcases idx i with h|h|h <;> rcases idx j with g|g|g <;>
      simp [h,g,part,C,compl,cup] <;> grind
  let P : I.Packing 3 := ⟨part,req,uniq⟩
  have he : P.hits = fun e => I.cutBit A e || I.cutBit B e := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [P.touched,Bool.or_eq_true]
    constructor
    · rintro ⟨i,hi⟩
      rcases idx i with h|h|h
      · subst i
        exact .inl hi
      · subst i
        exact .inr hi
      · subst i
        have hg : I.cutBit C e=true := hi
        simp only [cutBit,C,compl,cup] at hg ⊢
        grind
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
  refine ⟨P,?_⟩
  simp only [Packing.triple,partitionRow,he]

theorem OriginalRow.extended {r : I.Row} (hr : I.OriginalRow r) : I.PaperRow r := by
  cases hr with
  | cut S h => exact .cut S h
  | incompat Q hl => exact .incompat Q hl
  | partition A B hd ha hb hc =>
    obtain ⟨P,he⟩ := partition_packing A B hd ha hb hc
    rw [← he]
    exact .triple _

theorem OriginalRow.valid {r : I.Row} (hr : I.OriginalRow r) : r.Valid :=
  I.paper_valid hr.extended

theorem original_iff {x : I.Point} (hx : I.inBox x) :
    I.Relaxation x ↔ ∀ r : I.Row, I.OriginalRow r → (r.rhs:Rat) ≤ r.dot x := by
  constructor
  · exact fun h _ => h.original
  intro h
  refine ⟨hx,fun S hs => h _ (.cut S hs),?_,fun P hl => h _ (.incompat P hl)⟩
  intro A B hd ha hb hc
  rw [← partitionRow_dot]
  exact h _ (.partition A B hd ha hb hc)

theorem extended_iff {x : I.Point} (hx : I.inBox x) :
    I.Relaxation x ↔ ∀ r : I.Row, I.PaperRow r → (r.rhs:Rat) ≤ r.dot x :=
  ⟨fun h _ => h.rows,fun g => (original_iff hx).mpr (fun r hr => g r hr.extended)⟩

theorem integral_relaxation {F : I.Edges} (hf : I.feasible F) : I.Relaxation (I.integral F) :=
  (original_iff (x:=I.integral F) (fun _ => ⟨ind_nonneg _,ind_le _⟩)).mpr
    (fun _ hr => hr.valid F hf)
#print axioms integral_relaxation
#print axioms extended_iff
end ConstrainedForest.Instance

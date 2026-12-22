import BackupAgreement
/-! Count anchor occurrences, including parallel attachments at the same terminal. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

open FG
variable {x y z : Fin n} {G : Graph (Fin n)} {i : Edge (Fin n)}
    {α : Type} {Q : List α} {X : α → Mask n}


def anchors (G : Graph (Fin n)) (A : Mask n) :=
  (G.map Prod.fst ++ G.map Prod.snd).filter A

theorem anchor_left (hi : i ∈ G) (hx : A i.1=true) : i.1 ∈ anchors G A :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,hi,rfl⟩),hx⟩
theorem anchor_right (hi : i ∈ G) (hx : A i.2=true) : i.2 ∈ anchors G A :=
  List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,rfl⟩),hx⟩

theorem anchor_number (G : Graph (Fin n)) (A : Mask n) :
    ((anchors G A).length:Rat) = rs G (fun i => ind (A i.1)+ind (A i.2)) := by
  rw [anchors,←rs_ind,rs_append,rs_map,rs_map,rs_add]

theorem Connector.anchors_total (g : Connector r G) (hl : r.Legal) :
    rs r.kids (fun A => ((anchors G A).length:Rat))=2*(r.k-1) := by
  simp only [anchor_number]
  rw [rs_swap]
  have he : rs G (fun i => rs r.kids (fun A => ind (A i.1)+ind (A i.2))) =
      rs G (fun _ => 2) := by
    apply rs_congr
    intro i hi
    rw [rs_add,hl.count,hl.count,mem_verts.mp (g.supports i hi).1,mem_verts.mp (g.supports i hi).2,
      ind_true]
    decide +kernel
  rw [he,rs_const]
  exact (show ∀ a b : Rat, a+1=b → a*2=2*(b-1) by intros;grind) _ _ g.size
end ConstrainedForest.Strata

import ConstrainedForests
/-! A three-part row with unused vertices follows from the partition and cut rows in the manuscript. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet

variable {I : Instance}

def partitionWeight (x : I.Point) (A B : I.Cut) :=
  rs (List.finRange I.m) (fun e => x e*ind (I.cutBit A e || I.cutBit B e))

structure Relaxation (x : I.Point) : Prop where
  box : I.inBox x
  cut : I.Fractional x
  triple : ∀ A B : I.Cut, disj A B → I.f A=true → I.f B=true → I.f (compl (cup A B))=true →
    2 ≤ I.partitionWeight x A B
  incompat : ∀ {l : Nat} (Q : I.Packing l) (h : 0 < l),
    ((Q.incompat h).rhs:Rat) ≤ (Q.incompat h).dot x

namespace Packing
variable {l : Nat} (P : I.Packing l) (e : Fin I.m)
def occupied : I.Cut := fun a => (List.finRange l).any fun i => P.part i a

theorem occupied_iff (v : I.Vertex) : P.occupied v=true ↔ ∃ i, P.part i v=true := by
  simp [occupied,List.any_eq_true,mem_all]

theorem touched : P.hits e=true ↔ ∃ i, I.cutBit (P.part i) e=true := by
  simp [hits,num,List.length_pos_iff_exists_mem,List.mem_filter,mem_all]

theorem split_one {v w : I.Vertex} (hv : P.occupied v=true) (hw : P.occupied w=false) :
    rs (List.finRange l) (fun i => ind (P.part i v != P.part i w)) = 1 := by
  obtain ⟨a,ha⟩ := (P.occupied_iff v).mp hv
  have hn : ∀ i, P.part i w=false := by
    intro i
    cases h : P.part i w with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hw.symm.trans ((P.occupied_iff w).mpr ⟨i,h⟩)))
  rw [rs_one (a:=a)]
  · simp [ha,hn]
  intro i hi
  have hx : P.part i v=false := by
    cases h : P.part i v with
    | false => rfl
    | true => exact False.elim (hi (P.unique i a v h ha))
  simp [hx,hn]

theorem split_num (hc : I.cutBit P.occupied e=true) : (P.num e:Rat)=1 := by
  rw [P.num_cast]
  unfold cutBit at *
  cases hl : P.occupied (I.left e) <;> cases hr : P.occupied (I.right e) <;>
    simp [hl,hr] at hc
  · rw [← P.split_one hr hl]
    apply rs_congr
    intro i _
    simp [bne_comm]
  · exact P.split_one hl hr

theorem four_hits :
    (P.num e:Rat) + ind (I.cutBit P.occupied e) ≤ 2*ind (P.hits e) := by
  cases hc : I.cutBit P.occupied e with
  | true =>
    have he : P.num e = 1 := Rat.natCast_inj.mp (P.split_num e hc)
    simp [hits,he]
    decide +kernel
  | false =>
    have hu := P.num_le e
    have : P.num e=0 ∨ P.num e=1 ∨ P.num e=2 := by omega
    unfold hits
    rcases this with h|h|h <;> rw [h] <;> decide +kernel


theorem four_weight {x : I.Point} (h : I.Relaxation x) (hu : I.f P.occupied=true) :
    (l:Rat)+1 ≤ 2*rs (List.finRange I.m) (fun i => x i*ind (P.hits i)) := by
  have hi := rs_mono_fin (f:=fun _ : Fin l => (1:Rat))
    (h:=fun i => I.capY x (P.part i)) (fun i => h.cut _ (P.required i))
  rw [rs_const,List.length_finRange,Rat.mul_one] at hi
  have hz := h.cut _ hu
  rw [I.capY_sum] at hz
  simp only [capY_sum] at hi
  rw [rs_swap (f:=fun i e => x e*ind (I.cutBit (P.part i) e))] at hi
  apply Rat.le_trans (price_add hi hz)
  rw [←rs_add,←rs_smul]
  apply rs_mono_fin
  intro d
  rw [rs_smul,← P.num_cast,←Rat.mul_add]
  have ht := Rat.mul_le_mul_of_nonneg_left (P.four_hits d) (h.box d).1
  exact Rat.le_trans ht (by grind)

theorem occupied_three (Q : I.Packing 3) :
    Q.occupied=cup (cup (Q.part 0) (Q.part 1)) (Q.part 2) := by
  apply BSet.ext
  intro v
  rw [Q.occupied_iff]
  simp only [cup,Bool.or_eq_true]
  constructor
  · rintro ⟨i,hi⟩
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    grind
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem apart_three (Q : I.Packing 3) {i j : Fin 3} (hij : i ≠ j) : disj (Q.part i) (Q.part j) := by
  intro v h
  cases he : Q.part j v with
  | false => rfl
  | true => exact False.elim (hij (Q.unique i j v h he))

theorem triple_from_partition (Q : I.Packing 3) {x : I.Point} (h : I.Relaxation x) :
    2 ≤ Q.triple.dot x := by
  simp only [triple,Row.dot,bit_cast]
  cases hc : I.f (cup (Q.part 0) (Q.part 1)) with
  | true =>
    apply Rat.le_trans (h.triple _ _ (Q.apart_three (by decide)) (Q.required 0)
      (Q.required 1) (by rw [I.proper.symm,hc]))
    apply rs_mono_fin
    intro d
    apply Rat.mul_le_mul_of_nonneg_left _ (h.box d).1
    apply ind_mono
    rw [Q.touched,Bool.or_eq_true]
    rintro (hh|hh)
    · exact ⟨0,hh⟩
    · exact ⟨1,hh⟩
  | false =>
    have hd : disj (cup (Q.part 0) (Q.part 1)) (Q.part 2) := by
      intro v hv
      rcases Bool.or_eq_true _ _ |>.mp hv with hv|hv
      · exact Q.apart_three (by decide) v hv
      · exact Q.apart_three (by decide) v hv
    have hu : I.f Q.occupied=true := by rw [Q.occupied_three,I.proper.add hc hd,Q.required]
    have ht := Q.four_weight h hu
    simp only [Rat.natCast_ofNat] at ht
    grind

end Packing

theorem Relaxation.rows {x : I.Point} (h : I.Relaxation x) {r : I.Row} (hr : I.PaperRow r) :
    (r.rhs:Rat) ≤ r.dot x := by
  cases hr with
  | cut A ha => exact h.cut _ ha
  | triple Q => exact Q.triple_from_partition h
  | incompat Q hl => exact h.incompat Q hl

end ConstrainedForest.Instance

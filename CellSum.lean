import Virtual
/-! Summing a function over occupied cells of a partition.
Useful also when some names are identified at zero price. -/
set_option autoImplicit false
namespace ConstrainedForest.Blocks
open BSet
variable {n : Nat} (C : Blocks (Fin n))
def cellSum (P : BSet (Fin n)) (f : BSet (Fin n) → Rat) :=
  rs (List.finRange n) fun i => ind (C.onto P i) * f (C.cell i)
def rank (P : BSet (Fin n)) := mass (C.onto P)

theorem cellSum_rank (P : BSet (Fin n)) : C.cellSum P (fun _ => 1) = C.rank P := by
  simp [cellSum,rank,mass]

theorem cellSum_empty (f : BSet (Fin n) → Rat) : C.cellSum nil f = 0 := by
  apply rs_eq_zero
  intro i _
  have hh : C.onto nil i = false := by simp [onto,nil]
  simp [hh]

theorem cellSum_same {D : Blocks (Fin n)} {P : BSet (Fin n)}
    (h : ∀ i, P i = true → C.cell i = D.cell i) (f : BSet (Fin n) → Rat) :
    C.cellSum P f = D.cellSum P f := by
  have hr : ∀ u, P u = true → C.rep u = D.rep u := by
    intro u hu
    rw [rep,rep,h u hu]
  apply rs_congr
  intro i _
  have ho : C.onto P i = D.onto P i := by
    apply Bool.eq_iff_iff.mpr
    rw [C.onto_iff,D.onto_iff]
    exact ⟨fun ⟨u,hu,he⟩ => ⟨u,hu,(hr u hu).symm.trans he⟩,
      fun ⟨u,hu,he⟩ => ⟨u,hu,(hr u hu).trans he⟩⟩
  rw [ho]
  cases hi : D.onto P i with
  | false => simp
  | true =>
    obtain ⟨u,hu,he⟩ := D.onto_iff.mp hi
    have hc : C.cell u i = true := by rw [← (hr u hu).trans he]; exact C.rep_mem u
    have hd : D.cell u i = true := by rw [← he]; exact D.rep_mem u
    rw [← C.congr _ _ hc,← D.congr _ _ hd,h _ hu]

theorem remove_cell {P : BSet (Fin n)} {a : Fin n} (ha : P a = true)
    (f : BSet (Fin n) → Rat) :
    C.cellSum P f = C.cellSum (diff P (C.cell a)) f + f (C.cell a) := by
  let R := diff P (C.cell a)
  let g := fun i => ind (C.onto P i)*f (C.cell i) - ind (C.onto R i)*f (C.cell i)
  have h0 : ∀ i, i ≠ C.rep a → g i = 0 := by
    intro i hn
    have he : C.onto P i = C.onto R i := by
      apply Bool.eq_iff_iff.mpr
      rw [C.onto_iff,C.onto_iff]
      constructor
      · rintro ⟨u,hu,hr⟩
        have hc : C.cell a u = false := by
          cases he : C.cell a u with
          | true => exact False.elim (hn (hr.symm.trans (C.rep_eq.mpr he).symm))
          | false => rfl
        exact ⟨u,by simp [R,diff,hc,hu],hr⟩
      · rintro ⟨u,hu,hr⟩
        exact ⟨u,((Bool.and_eq_true _ _).mp hu).1,hr⟩
    unfold g
    rw [he]; grind
  have h1 : C.onto P (C.rep a) = true := C.onto_iff.mpr ⟨a,ha,rfl⟩
  have h2 : C.onto R (C.rep a) = false := by
    cases hi : C.onto R (C.rep a) with
    | false => rfl
    | true =>
      obtain ⟨u,hu,hr⟩ := C.onto_iff.mp hi
      simp [R,diff,C.rep_eq.mp hr.symm] at hu
  have hh : rs (List.finRange n) g = f (C.cell a) := by
    rw [rs_one h0]
    simp [g,h1,h2,← C.congr _ _ (C.rep_mem a)]
    grind
  unfold g at hh
  rw [rs_sub] at hh
  change C.cellSum P f - C.cellSum R f = _ at hh
  change C.cellSum P f = C.cellSum R f + _
  grind

theorem cellSum_join {P : BSet (Fin n)} {a b : Fin n} (ha : P a = true)
    (hb : P b = true) (hd : C.cell a b = false) (f : BSet (Fin n) → Rat) :
    C.cellSum P f + f (C.touch a b) =
    (C.join a b).cellSum P f + f (C.cell a) + f (C.cell b) := by
  have hb' : diff P (C.cell a) b = true := by simp [diff,hb,hd]
  have he : diff (diff P (C.cell a)) (C.cell b) = diff P (C.touch a b) := by
    funext i
    unfold diff touch cup
    cases C.cell a i <;> cases C.cell b i <;> simp
  have hh : C.cellSum (diff P (C.touch a b)) f =
      (C.join a b).cellSum (diff P (C.touch a b)) f := by
    apply C.cellSum_same
    intro i hi
    have hn : C.touch a b i = false := by
      simpa only [Bool.not_eq_true'] using ((Bool.and_eq_true _ _).mp hi).2
    funext u
    simp [join,hn]
  rw [C.remove_cell ha,C.remove_cell hb',he,hh,(C.join a b).remove_cell ha,
    show (C.join a b).cell a = C.touch a b from C.merge_cells a b]
  grind

theorem rank_join {P : BSet (Fin n)} {a b : Fin n} (ha : P a = true)
    (hb : P b = true) (hd : C.cell a b = false) :
    C.rank P = (C.join a b).rank P + 1 := by
  have h := C.cellSum_join ha hb hd (fun _ => 1)
  rw [cellSum_rank,cellSum_rank] at h
  grind

theorem card_join {P : BSet (Fin n)} {a b : Fin n} (ha : P a = true)
    (hb : P b = true) (hd : C.cell a b = false) :
    card (C.onto P) = card ((C.join a b).onto P) + 1 := by
  have h := C.rank_join ha hb hd
  unfold rank at h
  rw [mass_card,mass_card] at h
  exact Nat.le_antisymm (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add,Rat.natCast_ofNat,h]; exact Rat.le_refl))
    (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add,Rat.natCast_ofNat,h]; exact Rat.le_refl))

theorem rank_one {P : BSet (Fin n)} {a : Fin n} (ha : P a = true)
    (ho : ∀ u, P u = true → C.cell a u = true) : C.rank P = 1 := by
  have he : diff P (C.cell a) = nil := by
    funext i
    cases hi : P i with
    | false => simp [diff,hi,nil]
    | true => simp [diff,hi,ho i hi,nil]
  rw [← cellSum_rank,C.remove_cell ha,he,cellSum_empty,Rat.zero_add]

end ConstrainedForest.Blocks

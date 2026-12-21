import Laminar
import Pruning
/-! Cardinality estimates for bridges and forests, and fixed representatives
of blocks. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
variable {n : Nat}
def mass (A : BSet (Fin n)) : Rat := rs (List.finRange n) (fun i => ind (A i))

theorem mass_card (A : BSet (Fin n)) : mass A = (card A:Rat) := rs_ind _ _
theorem mass_nonneg (A : BSet (Fin n)) : 0 ≤ mass A :=
  rs_nonneg (fun _ _ => ind_nonneg _)
theorem mass_mono {A B : BSet (Fin n)} (h : sub A B) : mass A ≤ mass B :=
  rs_mono_fin (fun i => ind_mono (h i))

theorem mass_positive {A : BSet (Fin n)} {a : Fin n} (ha : A a = true) : 1 ≤ mass A := by
  have h := rs_ge (xs:=List.finRange n) (f:=fun i => ind (A i))
    (fun _ _ => ind_nonneg _) (mem_all a)
  dsimp only at h
  rwa [ha,ind_true] at h

theorem mass_nil : mass (nil : BSet (Fin n)) = 0 := rs_zero _
theorem mass_all : mass (all : BSet (Fin n)) = (n:Rat) := by
  change rs (List.finRange n) (fun _ => 1) = _
  rw [rs_const,List.length_finRange,Rat.mul_one]

theorem mass_split (A S : BSet (Fin n)) :
    mass A = mass (cap A S)+mass (diff A S) := by
  unfold mass
  rw [← rs_add]
  apply rs_congr
  intro i _
  cases ha : A i <;> cases hs : S i <;> simp [cap,diff,ha,hs]

theorem card_strict {A B : BSet (Fin n)} (hs : sub A B)
    {e : Fin n} (he : B e = true) (he' : A e = false) : card A < card B := by
  apply Nat.lt_of_not_ge
  intro h
  have := card_reverse hs h e he
  grind

theorem card_le_n (A : BSet (Fin n)) : card A ≤ n := by
  unfold card
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; exact Nat.le_refl _)

theorem mass_point (v : Fin n) : mass (Proper.singleton v) = 1 := by
  unfold mass
  rw [rs_one (a:=v)]
  · simp [Proper.singleton]
  · intro i hi
    have he : (i == v) = false := by simp [hi]
    simp [Proper.singleton,he]

theorem mass_add {A B : BSet (Fin n)} (h : disj A B) :
    mass (cup A B) = mass A+mass B := by
  unfold mass
  rw [← rs_add]
  apply rs_congr
  intro v _
  have := h v
  cases ha : A v <;> cases hb : B v <;> simp [cup,ha,hb] <;> grind

theorem mass_zero_of_empty {A : BSet (Fin n)} (h : ¬∃ v, A v = true) : mass A = 0 := by
  apply rs_eq_zero
  intro i _
  cases hi : A i with
  | true => exact False.elim (h ⟨i,hi⟩)
  | false => rfl

namespace Blocks
variable (C : Blocks (Fin n))
def rep (v : Fin n) : Fin n := ((List.finRange n).find? (C.cell v)).getD v

theorem rep_found (v : Fin n) :
    (List.finRange n).find? (C.cell v) = some (C.rep v) := by
  unfold rep
  cases he : (List.finRange n).find? (C.cell v) with
  | some x => rfl
  | none => exact False.elim (List.find?_eq_none.mp he v (mem_all v) (C.refl v))

theorem rep_mem (v : Fin n) : C.cell v (C.rep v) = true :=
  List.find?_some (C.rep_found v)

theorem rep_eq {v w : Fin n} : C.rep v = C.rep w ↔ C.cell v w = true := by
  constructor
  · intro h
    have hh := C.rep_mem v
    rw [h] at hh
    exact C.trans hh (C.symm (C.rep_mem w))
  · intro h
    have hv := C.rep_found v
    rw [C.congr v w h,C.rep_found] at hv
    exact (Option.some.inj hv).symm

@[simp] theorem rep_rep (v : Fin n) : C.rep (C.rep v) = C.rep v :=
  C.rep_eq.mpr (C.symm (C.rep_mem v))

def selected (v : Fin n) : Bool := decide (C.rep v = v)

theorem selected_rep (v : Fin n) : C.selected (C.rep v) = true := by simp [selected]

theorem image_cell {v : Fin n} (hv : C.selected v = true) :
    (fun u => Proper.singleton v (C.rep u)) = C.cell v := by
  have h : C.rep v = v := of_decide_eq_true hv
  apply BSet.ext
  intro u
  rw [← C.rep_eq,h]
  simp only [Proper.singleton,beq_iff_eq]
  exact eq_comm

theorem image_nil {v : Fin n} (hv : C.selected v = false) :
    (fun u => Proper.singleton v (C.rep u)) = nil := by
  apply BSet.ext
  intro u
  simp only [Proper.singleton,beq_iff_eq,nil,Bool.false_eq_true,iff_false]
  intro h
  have := C.selected_rep u
  rw [h] at this
  grind

theorem stable_rep (S : BSet (Fin n)) :
    C.stable S ↔ ∀ v, S (C.rep v) = S v := by
  constructor
  · exact fun h v => (h v _ (C.rep_mem v)).symm
  · intro h v w hvw
    exact (h v).symm.trans ((congrArg S (C.rep_eq.mpr hvw)).trans (h w))

theorem reps_partition (v : Fin n) :
    rs (List.finRange n) (fun u => ind (C.selected u)*ind (C.cell u v)) = 1 := by
  rw [rs_one (a:=C.rep v)]
  · rw [C.selected_rep,C.symm (C.rep_mem v)]
    simp
  · intro u hne
    cases hu : C.selected u with
    | false => simp
    | true =>
      cases hc : C.cell u v with
      | false => simp
      | true =>
        have h : C.rep u = u := of_decide_eq_true hu
        exact False.elim (hne (h.symm.trans (C.rep_eq.mpr hc)))

end Blocks

theorem count_fibers {m : Nat} (p : Fin m → Fin n) (a : Fin m → Rat) :
    rs (List.finRange n) (fun v => rs (List.finRange m) (fun e =>
      if p e = v then a e else 0)) = rs (List.finRange m) a := by
  rw [rs_swap (f:=fun v e => if p e = v then a e else 0)]
  apply rs_congr
  intro e _
  rw [rs_one (a:=p e) (by intro v hv; simp [Ne.symm hv])]
  simp

theorem count_subimage {m : Nat} (p : Fin m → Fin n) (a : Fin m → Rat) (b : Fin n → Rat)
    (le : ∀ v, rs (List.finRange m) (fun e => if p e = v then a e else 0) ≤ b v) :
    rs (List.finRange m) a ≤ rs (List.finRange n) b := by
  rw [← count_fibers p a]
  exact rs_mono_fin le

end ConstrainedForest

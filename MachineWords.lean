import MachineHeight
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Decoding a raw tape cannot silently introduce arbitrary precision. The two list reductions also have linear binary height, including their intermediate suffix reductions. -/
namespace Word
theorem positive (w : Word) : 0 < w.size := by
  cases w <;> simp [size,rsize]

theorem asNat_size (w : Word) : w.asNat ≤ w.size := by
  cases w <;> simp [asNat,size]
theorem asInt_size (w : Word) : w.asInt.natAbs ≤ w.size := by
  cases w <;> simp [asInt,size]
theorem asRat_size (w : Word) : rsize w.asRat ≤ w.size+4 := by
  have hz : rsize 0=4 := by decide +kernel
  cases w <;> simp [asRat,size,hz]

theorem left_size (w : Word) : w.left.size ≤ w.size := by
  have h := w.positive
  cases w <;> simp only [left,size] at * <;> omega
theorem right_size (w : Word) : w.right.size ≤ w.size := by
  have h := w.positive
  cases w <;> simp only [right,size] at * <;> omega

theorem items_size (w : Word) : w.items.length ≤ w.size := by
  induction w with
  | node a b _ ih => simp only [items,List.length_cons,size]; omega
  | _ => exact Nat.zero_le _

theorem elem_size (w : Word) (a : Word) (h : a ∈ w.items) : a.size ≤ w.size := by
  induction w with
  | node x y _ ih =>
    rw [size]
    rcases List.mem_cons.mp h with rfl|ha
    · omega
    have := ih ha
    omega
  | _ => contradiction

theorem index_size (w : Word) (i : Nat) : (w.items[i]?.getD .nil).size ≤ w.size := by
  cases h : w.items[i]? with
  | none => exact w.positive
  | some x => exact elem_size w x (List.mem_of_getElem? h)

theorem numbers_size (w : Word) :
    Height (6*w.size) w.numbers.sum ∧ Height (6*w.size) (w.numbers.foldr (· * ·) 1) := by
  induction w with
  | node a b _ ih =>
    have ha := (Height.self a.asRat).mono a.asRat_size
    have h : (node a b).numbers = a.asRat :: b.numbers := rfl
    rw [h,List.sum_cons,List.foldr_cons,size]
    exact ⟨(ha.add ih.1).mono (by omega),(ha.mul ih.2).mono (by omega)⟩
  | _ => exact ⟨Height.zero.mono (Nat.zero_le _),Height.one.mono (Nat.zero_le _)⟩
end Word

theorem int_size (a : Int) : rsize (a:Rat) ≤ a.natAbs+4 := by
  rw [rsize,Rat.num_intCast,Rat.den_intCast,show Nat.log2 1=0 by decide]
  have := Nat.log2_le_self a.natAbs
  omega
theorem nat_size (a : Nat) : rsize (a:Rat) ≤ a+4 := by
  simpa only [Rat.intCast_natCast,Int.natAbs_natCast] using int_size (a:Int)
theorem modulus_size (a b : Int) : (a%b).natAbs ≤ a.natAbs+b.natAbs := by
  by_cases he : b=0
  · simp [he]
  have h := Int.emod_lt a he
  have h' := Int.emod_nonneg a he
  omega
theorem numerator_size (x : Rat) : x.num.toNat.log2 ≤ rsize x :=
  Nat.le_trans (Height.logMono (show x.num.toNat ≤ x.num.natAbs by omega))
    (by unfold rsize; omega)
theorem denominator_size (x : Rat) : x.den.log2 ≤ rsize x := by unfold rsize; omega
end ConstrainedForest.PT

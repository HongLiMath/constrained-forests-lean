import MeanLevel
/-! Exact rotation invariance of the finite phase average. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
variable {N : Nat}
def rotate (j : Int) (q : Fin N) : Fin N :=
  let x := (q.val:Int)+j
  ⟨(x % (N:Int)).toNat, by
    have h0 : (0:Int) < ↑N := by have := q.isLt; omega
    have h1 := Int.emod_nonneg x (show (N:Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x h0
    omega⟩

theorem rotate_val (j : Int) (q : Fin N) :
    ((rotate j q).val:Int) = ((q.val:Int)+j) % (N:Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := q.isLt; omega))

theorem rotate_add (i j : Int) (q : Fin N) : rotate j (rotate i q) = rotate (i+j) q := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [rotate_val,rotate_val,rotate_val,Int.emod_add_emod,Int.add_assoc]

theorem rotate_zero (q : Fin N) : rotate 0 q = q := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [rotate_val,Int.add_zero,Int.emod_eq_of_lt (by omega) (by omega)]

theorem rotate_back (i : Int) (q : Fin N) : rotate (-i) (rotate i q) = q := by
  rw [rotate_add,show i + -i = 0 by omega,rotate_zero]
theorem rotate_fwd (i : Int) (q : Fin N) : rotate i (rotate (-i) q) = q := by
  rw [rotate_add,show -i+i = 0 by omega,rotate_zero]

theorem rotation_sum (i : Int) (f : Fin N → Rat) :
    rs (List.finRange N) (fun q => f (rotate i q)) = rs (List.finRange N) f := by
  rw [← count_fibers (rotate i) (fun q => f (rotate i q))]
  apply rs_congr
  intro q _
  rw [rs_one (a:=rotate (-i) q) (by
    intro p hp
    have hn : rotate i p ≠ q := by
      intro he
      rw [← he,rotate_back] at hp
      contradiction
    simp [hn])]
  simp [rotate_fwd]

theorem end_count (u w : Nat) :
    rs (List.finRange (u+w)) (fun i => ind (decide (u ≤ i.val))) = (w:Rat) := by
  induction u with
  | zero =>
    have h := rs_const (List.finRange (0+w)) 1
    simpa using h
  | succ u ih =>
    rw [Nat.succ_add,List.finRange_succ,rs_cons,rs_map]
    simp only [Fin.val_zero,decide_eq_false (show ¬u+1 ≤ 0 by omega),ind_false,Rat.zero_add,
      Fin.val_succ,Nat.succ_le_succ_iff]
    exact ih

theorem buffer_count (u w : Nat) (j : Int) :
    rs (List.finRange (u+w)) (fun q => ind (decide (u ≤ (rotate (-j) q).val))) = (w:Rat) :=
  (rotation_sum (-j) (fun i : Fin (u+w) => ind (decide (u ≤ i.val)))).trans (end_count u w)
end ConstrainedForest.Rounding

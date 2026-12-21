import PhaseCycle
/-! The phase period may be huge. The executable search checks only zero
and the exit phases of occupied dyadic intervals. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
variable {N : Nat}

def bufferedAt (u : Nat) (q : Fin N) (j : Int) := decide (u ≤ (rotate (-j) q).val)
def bufferCost (u : Nat) (xs : List Rat) (q : Fin N) :=
  rs xs (fun p => p * ind (bufferedAt u q (decade p)))

theorem prev_val {q : Fin N} (hq : 0 < q.val) : (rotate (-1) q).val + 1 = q.val := by
  have h := rotate_val (-1) q
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

theorem buffer_step {q : Fin N} {z : Fin N} (hz : z.val = 0)
    (u : Nat) (j : Int) (he : q ≠ rotate j z) :
    bufferedAt u (rotate (-1) q) j = true → bufferedAt u q j = true := by
  have hn : 0 < (rotate (-j) q).val := by
    apply Nat.pos_of_ne_zero
    intro hh
    apply he
    have he' : rotate (-j) q = z := Fin.ext (hh.trans hz.symm)
    rw [← he',rotate_fwd]
  have hh := prev_val hn
  unfold bufferedAt
  rw [rotate_add,Int.add_comm,← rotate_add]
  simp only [decide_eq_true_eq]
  omega

def candidates (z : Fin N) (xs : List Rat) := z :: xs.map (fun p => rotate (decade p) z)
def optPhase (u : Nat) (z : Fin N) (xs : List Rat) :=
  (argmin (bufferCost u xs) (candidates z xs)).getD z

theorem dominates_prev {z : Fin N} (hz : z.val = 0)
    {xs : List Rat} (hx : ∀ p ∈ xs, 0 ≤ p) {q : Fin N} (hq : q ∉ candidates z xs) (u : Nat) :
    bufferCost u xs (rotate (-1) q) ≤ bufferCost u xs q := by
  apply rs_mono
  intro p hp
  apply Rat.mul_le_mul_of_nonneg_left _ (hx p hp)
  apply ind_mono
  apply buffer_step hz
  intro he
  exact hq (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,he.symm⟩))

theorem opt_le {z : Fin N} (hz : z.val = 0) {xs : List Rat} (hx : ∀ p ∈ xs, 0 ≤ p)
    (u : Nat) (q : Fin N) :
    bufferCost u xs (optPhase u z xs) ≤ bufferCost u xs q := by
  obtain ⟨a,ha⟩ := argmin_exists (w:=bufferCost u xs) (xs:=candidates z xs)
    ⟨z,List.mem_cons_self⟩
  have he : optPhase u z xs = a := by rw [optPhase,ha]; rfl
  rw [he]
  have hs : ∀ k : Nat, ∀ r : Fin N, r.val ≤ k → bufferCost u xs a ≤ bufferCost u xs r := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have hh : r = z := Fin.ext (by omega)
      rw [hh]
      exact (argmin_spec ha).2 _ List.mem_cons_self
    | succ k ih =>
      intro r hr
      by_cases hm : r ∈ candidates z xs
      · exact (argmin_spec ha).2 r hm
      · have hn : 0 < r.val := by
          apply Nat.pos_of_ne_zero
          intro hh
          have hh' : r = z := Fin.ext (by omega)
          rw [hh'] at hm
          exact hm List.mem_cons_self
        have h1 := prev_val hn
        exact Rat.le_trans (ih _ (by omega)) (dominates_prev hz hx hm u)
  exact hs _ q (Nat.le_refl _)

theorem count_cost (u w : Nat) (xs : List Rat) :
    rs (List.finRange (u+w)) (bufferCost u xs) = rs xs id * (w:Rat) := by
  unfold bufferCost
  rw [rs_swap (List.finRange (u+w)) xs (fun q p => p * ind (bufferedAt u q (decade p))),
    ← rs_mul]
  apply rs_congr
  intro p _
  rw [rs_smul]
  exact congrArg (fun y => p*y) (buffer_count u w (decade p))

theorem phase_average {u w : Nat} {z : Fin (u+w)} (hz : z.val = 0)
    {xs : List Rat} (hx : ∀ p ∈ xs, 0 ≤ p) :
    ((u+w:Nat):Rat)*bufferCost u xs (optPhase u z xs) ≤ rs xs id*(w:Rat) := by
  rw [← count_cost]
  have he := rs_const (List.finRange (u+w)) (bufferCost u xs (optPhase u z xs))
  rw [List.length_finRange] at he
  rw [← he]
  exact rs_mono (fun q _ => opt_le hz hx u q)
end ConstrainedForest.Rounding

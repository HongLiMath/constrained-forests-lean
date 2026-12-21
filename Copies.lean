import Scaled
/-! Recovering a polynomial list of unit copies from a normal point.
The operation uses only y, even after the earlier contractions. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
variable (I : Instance)
def denominator : Rat := gridQ (I.N:Rat)-(I.m:Rat)
/-- The cap protects the table size even on off-grid intermediate inputs.
    On every normal input, the equality below proves that it is inactive. -/
def pairsAt (y : I.Point) (e : Fin I.m) : Nat :=
  min (y e*I.denominator/2).floor.toNat (I.N^5)
def copies (y : I.Point) (e : Fin I.m) : Nat := 2*I.pairsAt y e
def copySize : Rat := (2/thresholdCF)/I.denominator

theorem q_cast : ((I.N^5:Nat):Rat) = gridQ (I.N:Rat) := by
  show ((I.N^5:Nat):Rat) = _
  simp only [show I.N^5 = I.N*I.N*I.N*I.N*I.N by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul],Rat.natCast_mul,gridQ]

theorem pairs_grid (x : I.Point) (hx : I.inBox x) (e : Fin I.m) :
    I.pairsAt (I.gridPoint x) e = (gridQ (I.N:Rat)*x e).floor.toNat := by
  unfold pairsAt denominator
  rw [I.grid_multiple]
  have he : ∀ a : Rat, 2*a/2 = a := by
    intro a
    have h := twice_half (2*a)
    grind
  rw [he,Rat.floor_intCast]
  apply Nat.min_eq_left
  rw [Int.toNat_le,← Rat.intCast_le_intCast,Rat.intCast_natCast,I.q_cast]
  have h := Rat.mul_le_mul_of_nonneg_left (hx e).2 (Rat.le_of_lt I.gridQ_pos)
  rw [Rat.mul_one] at h
  exact Rat.le_trans (Rat.floor_le _) h

theorem copies_bound {y : I.Point} (_hy : I.normal y) (e : Fin I.m) :
    I.copies y e ≤ 2*I.N^5 :=
  Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

theorem copies_exact {y : I.Point} (hy : I.normal y) (e : Fin I.m) :
    (I.copies y e:Rat) = y e * I.denominator := by
  obtain ⟨x,hx,rfl⟩ := hy
  have ht := Rat.mul_nonneg (Rat.le_of_lt I.gridQ_pos) (hx e).1
  have hp : 0 ≤ (gridQ (I.N:Rat)*x e).floor :=
    Rat.le_floor_iff.mpr (by rw [Rat.intCast_zero]; exact ht)
  unfold copies denominator
  rw [I.pairs_grid x hx,Rat.natCast_mul,Rat.natCast_ofNat,← Rat.intCast_natCast,
    Int.toNat_of_nonneg hp,I.grid_multiple]

theorem copy_pos : 0 < I.copySize := by
  have h := factor_pos threshold_bounds.1
  have hd : 0 < I.denominator := I.grid_pos
  have h1 : I.copySize * I.denominator = 2/thresholdCF := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  exact (show ∀ a b c : Rat, 0 < a → 0 < b → c*b = a → 0 < c by
    intro a b c ha hb hc
    apply Rat.not_le.mp
    intro he
    have := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt hb)
    grind) _ _ _ h hd h1

theorem copy_exact {w : I.Site} (h : w.Good) (e : Fin I.m) :
    I.copySize * (I.copies w.y e:Rat) = w.scaled e := by
  rw [I.copies_exact h.normal,Rat.mul_comm (w.y e),← Rat.mul_assoc]
  unfold copySize
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (show 0 < I.denominator from I.grid_pos))]
  rfl

theorem copies_live {y : I.Point} (hy : I.normal y) (e : Fin I.m) :
    0 < I.copies y e ↔ 0 < y e := by
  rw [← Rat.natCast_pos,I.copies_exact hy]
  have hd : 0 < I.denominator := I.grid_pos
  constructor
  · intro he
    apply Rat.not_le.mp
    intro hn
    have := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt hd)
    grind
  · exact fun h => Rat.mul_pos h hd

end ConstrainedForest.Instance

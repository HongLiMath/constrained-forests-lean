import PTRatSize
import MachineOps
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Elementary binary size bounds. Heights add when multiplying rationals. The addition bound uses a product denominator, followed by reduction. -/
def Height (k : Nat) (x : Rat) := ∃ d, Scale d k ∧ OnGrid d k x

namespace Height
variable {j k : Nat} {x y : Rat}

theorem zero : Height 0 0 := ⟨_,Scale.one,.zero ..⟩
theorem one : Height 0 1 := ⟨1,Scale.one,1,by decide,by decide +kernel⟩
theorem two : Height 1 2 := ⟨1,Scale.one.mono (by decide),2,by decide,by decide +kernel⟩
theorem self (x : Rat) : Height (rsize x) x := ⟨_,Scale.den x,OnGrid.self x⟩
theorem mono (h : Height k x) (he : k ≤ j) : Height j x := by
  obtain ⟨d,hd,hx⟩ := h
  exact ⟨d,hd.mono he,hx.mono he⟩

theorem bits (h : Height k x) : rsize x ≤ k+k+4 := by
  obtain ⟨_,hd,hx⟩ := h
  exact hx.bits hd
theorem neg (h : Height k x) : Height k (-x) := by
  obtain ⟨d,hd,hx⟩ := h
  exact ⟨d,hd,hx.neg⟩
theorem mul (h : Height k x) (g : Height j y) : Height (k+j) (x*y) := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := g
  exact ⟨a*b,ha.mul hb,hx.mul hy⟩
theorem add (h : Height k x) (g : Height j y) : Height (k+j+1) (x+y) := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := g
  exact ⟨a*b,(ha.mul hb).mono (Nat.le_succ _),(hx.enlarge hb).add (hy.extend ha)⟩
theorem sub (h : Height k x) (g : Height j y) : Height (k+j+1) (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact h.add g.neg
theorem pow (h : Height k x) (n : Nat) : Height (k*n) (x^n) := by
  induction n with
  | zero => rw [Nat.mul_zero,Rat.pow_zero]; exact one
  | succ n ih =>
    rw [Nat.mul_succ,Rat.pow_succ]
    exact ih.mul h

theorem exp (a : Int) : rsize ((2:Rat)^a) ≤ a.natAbs+a.natAbs+4 := by
  have ht := (two.pow a.natAbs).bits
  rw [Nat.one_mul] at ht
  rcases (show a = (a.natAbs:Int) ∨ a = -(a.natAbs:Int) by omega) with h|h
  · rw [show (2:Rat)^a = 2^a.natAbs by conv => lhs; rw [h,Rat.zpow_natCast]]
    exact ht
  have hx : (2:Rat)^a = (2^a.natAbs:Rat)⁻¹ := by
    conv => lhs; rw [h,Rat.zpow_neg,Rat.zpow_natCast]
  rw [hx]
  exact Nat.le_trans (reciprocal_size _) ht

theorem logMono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hz : a=0
  · simp [hz]
  exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self))

theorem floor (x : Rat) : rsize (x.floor:Rat) ≤ rsize x := by
  have he := logMono (Int.natAbs_ediv_le_natAbs x.num (x.den:Int))
  unfold rsize
  rw [Rat.floor_def,Rat.num_intCast,Rat.den_intCast,show Nat.log2 1=0 by decide]
  omega
end Height
end ConstrainedForest.PT

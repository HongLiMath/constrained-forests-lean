import AfterTriple
/-! Exact dyadic coordinates. The exponent is found by comparing
the bit lengths of the numerator and denominator and doing one test. -/
set_option autoImplicit false
namespace ConstrainedForest
def twoZ (j : Int) : Rat := 2^j
theorem twoZ_pos (j : Int) : 0 < twoZ j := Rat.zpow_pos (by decide +kernel)
theorem twoZ_add (i j : Int) : twoZ (i+j) = twoZ i * twoZ j :=
  Rat.zpow_add (by decide +kernel) _ _
theorem twoZ_succ (j : Int) : twoZ (j+1) = 2*twoZ j := by
  rw [twoZ_add,show twoZ 1 = 2 from Rat.zpow_one _,Rat.mul_comm]

theorem twoZ_nat (k : Nat) : twoZ (k:Int) = ((2^k : Nat):Rat) := by
  rw [twoZ,Rat.zpow_natCast,Rat.natCast_pow,Rat.natCast_ofNat]

theorem twoZ_ratio {i j : Int} (h : i ≤ j) : ∃ k : Nat, 0 < k ∧ twoZ j = twoZ i * (k:Rat) := by
  refine ⟨2^(j-i).toNat,Nat.pow_pos (by decide),?_⟩
  rw [← twoZ_nat,← twoZ_add,show i+((j-i).toNat:Int) = j by omega]

theorem twoZ_mono {i j : Int} (h : i ≤ j) : twoZ i ≤ twoZ j := by
  obtain ⟨k,hk,he⟩ := twoZ_ratio h
  have h1 : (1:Rat) ≤ k := Rat.natCast_le_natCast.mpr (show 1 ≤ k from hk)
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (twoZ_pos i))
  rwa [Rat.mul_one,← he] at h2
theorem twoZ_gap {i j : Int} (h : i < j) : 2*twoZ i ≤ twoZ j := by
  rw [← twoZ_succ]
  exact twoZ_mono (by omega)

theorem twoZ_half (k : Nat) : twoZ (-(k:Int)) = halfPow k := by
  induction k with
  | zero => simp [twoZ,halfPow,Rat.zpow_zero,Rat.pow_zero]
  | succ k ih =>
    rw [show -((k+1:Nat):Int) = -(k:Int)+(-1) by omega,twoZ_add,ih,hp_add]
    exact congrArg (fun r => halfPow k * r) (show twoZ (-1) = halfPow 1 by decide +kernel)

def rough (p : Rat) : Int := (p.num.toNat.log2:Int) - (p.den.log2:Int)
def decade (p : Rat) : Int := if twoZ (rough p) ≤ p then rough p else rough p-1
def baseTwo (p : Rat) := twoZ (decade p)

theorem log_encloses {n : Nat} (h : 0 < n) :
    twoZ (n.log2:Int) ≤ (n:Rat) ∧ (n:Rat) < 2*twoZ (n.log2:Int) := by
  rw [← twoZ_succ,show (n.log2:Int)+1 = ((n.log2+1:Nat):Int) by omega,twoZ_nat,twoZ_nat]
  exact ⟨Rat.natCast_le_natCast.mpr (Nat.log2_self_le (by omega)),
    Rat.natCast_lt_natCast.mpr Nat.lt_log2_self⟩

theorem rat_num_id {p : Rat} (hp : 0 < p) :
    0 < p.num.toNat ∧ p*(p.den:Rat) = (p.num.toNat:Rat) := by
  have hn := Rat.num_nonneg.mpr (Rat.le_of_lt hp)
  have hd := Rat.natCast_pos.mpr p.den_pos
  have he := Rat.num_divInt_den p
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at he
  have hi : p*(p.den:Rat) = (p.num.toNat:Rat) := by
    rw [← Rat.intCast_natCast p.num.toNat,Int.toNat_of_nonneg hn]
    exact (congrArg (fun x => x*(p.den:Rat)) he.symm).trans (Rat.div_mul_cancel (Rat.ne_of_gt hd))
  exact ⟨Rat.natCast_pos.mp (hi ▸ Rat.mul_pos hp hd),hi⟩

theorem rough_bounds {p : Rat} (hp : 0 < p) :
    twoZ (rough p) < 2*p ∧ p < 2*twoZ (rough p) := by
  obtain ⟨hn,he⟩ := rat_num_id hp
  obtain ⟨h1,h2⟩ := log_encloses hn
  obtain ⟨h3,h4⟩ := log_encloses p.den_pos
  have hh : twoZ (rough p)*twoZ (p.den.log2:Int) = twoZ (p.num.toNat.log2:Int) := by
    rw [← twoZ_add,rough,Int.sub_add_cancel]
  have h5 := Rat.mul_lt_mul_of_pos_left h4 (twoZ_pos (rough p))
  have h6 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt (twoZ_pos (rough p)))
  have hd := Rat.natCast_pos.mpr p.den_pos
  constructor <;> apply (Rat.mul_lt_mul_right hd).mp <;> grind

theorem decade_bounds {p : Rat} (hp : 0 < p) : baseTwo p ≤ p ∧ p < 2*baseTwo p := by
  obtain ⟨h1,h2⟩ := rough_bounds hp
  unfold baseTwo decade
  split
  · exact ⟨by assumption,h2⟩
  next h =>
    have he := twoZ_succ (rough p-1)
    rw [Int.sub_add_cancel] at he
    constructor <;> grind

theorem decade_mono {p q : Rat} (hp : 0 < p) (h : p ≤ q) : decade p ≤ decade q := by
  have e := (decade_bounds hp).1
  have f := (decade_bounds (lt_le hp h)).2
  apply Int.le_of_not_gt
  intro ht
  exact (Rat.not_lt.mpr (twoZ_gap ht)) (le_lt (Rat.le_trans e h) f)
end ConstrainedForest

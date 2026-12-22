import MachineWords
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Length increase of individual instructions on arbitrary inputs. Natural and integer exponents are unary. Rational exponents are not allowed. -/
set_option maxHeartbeats 1800000
def unaryBound (n : Nat) := 20*n+20
def binaryBound (n : Nat) := 2*((n+4)*(n+4))+20*n+30

theorem Unary.bound (u : Unary) (v : Word) : (u.act v).size ≤ unaryBound v.size := by
  have hn := v.asNat_size
  have hi := v.asInt_size
  have hr := v.asRat_size
  unfold unaryBound
  cases u <;> simp only [act,Word.size,Int.natAbs_natCast,Int.natAbs_neg]
  case toRat => have := nat_size v.asNat; omega
  case fromInt => have := int_size v.asInt; omega
  case rneg => have := (Height.self v.asRat).neg.bits; omega
  case rinv => have := reciprocal_size v.asRat; omega
  case rfloor => have := Height.floor v.asRat; omega
  case numerator => have := numerator_size v.asRat; omega
  case denominator => have := denominator_size v.asRat; omega
  case exp => have := Height.exp v.asInt; omega
  case units => have := v.numbers_size.1.bits; omega
  case product => have := v.numbers_size.2.bits; omega
  case len => have := v.items_size; omega
  all_goals omega

theorem Binary.bound (u : Binary) (v w : Word) :
    (u.act v w).size ≤ binaryBound (v.size+w.size) := by
  have hn := v.asNat_size
  have hm := w.asNat_size
  have hi := v.asInt_size
  have hj := w.asInt_size
  have hr := v.asRat_size
  have hs := w.asRat_size
  let a := v.size+w.size+4
  have hl : v.asNat ≤ a := by unfold a; omega
  have hk : w.asNat ≤ a := by unfold a; omega
  have hc : rsize v.asRat ≤ a := by unfold a; omega
  unfold binaryBound
  cases u <;> simp only [act,Word.size]
  case nmul => have h := Nat.mul_le_mul hl hk; unfold a at h; omega
  case ndiv => have := Nat.div_le_self v.asNat w.asNat; omega
  case nmod => have := Nat.mod_le v.asNat w.asNat; omega
  case iadd => have := Int.natAbs_add_le v.asInt w.asInt; omega
  case isub => have := Int.natAbs_sub_le v.asInt w.asInt; omega
  case imod => have := modulus_size v.asInt w.asInt; omega
  case radd => have := ((Height.self v.asRat).add (Height.self w.asRat)).bits; omega
  case rsub => have := ((Height.self v.asRat).sub (Height.self w.asRat)).bits; omega
  case rmul => have := ((Height.self v.asRat).mul (Height.self w.asRat)).bits; omega
  case rdiv =>
    rw [Rat.div_def]
    have := ((Height.self v.asRat).mul ((Height.self _).mono (reciprocal_size w.asRat))).bits
    omega
  case rpow =>
    have h := Nat.mul_le_mul hc hk
    unfold a at h
    have := ((Height.self v.asRat).pow w.asNat).bits
    omega
  case index => have := v.index_size w.asNat; omega
  all_goals omega
#print axioms Binary.bound
end ConstrainedForest.PT

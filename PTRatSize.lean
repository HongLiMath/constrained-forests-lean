import TapeLanguage
/-! Binary height on a common grid. Reduction to lowest terms can only decrease the numerator and denominator. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
def OnGrid (d k : Nat) (x : Rat) := ∃ z : Int, z.natAbs ≤ 2^k ∧ x*(d:Rat)=(z:Rat)

structure Scale (d k : Nat) : Prop where
  pos : 0 < d
  small : d ≤ 2^k

theorem reciprocal_size (x : Rat) : rsize x⁻¹ ≤ rsize x := by
  unfold rsize
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_sign,Int.natAbs_natCast]
  split
  · simp [show Nat.log2 1=0 by decide]
  · rw [Nat.one_mul,Nat.add_comm x.den.log2]
    exact Nat.le_refl _

theorem log_le_pow {a k : Nat} (h : a ≤ 2^k) : a.log2 ≤ k := by
  by_cases he : a = 0
  · simp [he]
  exact Nat.le_of_lt_succ ((Nat.log2_lt he).mpr
    (Nat.lt_of_le_of_lt h (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)))

theorem pow_bound {a k : Nat} (h : a.log2 < k) : a ≤ 2^k :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) h)

variable {d e k l m : Nat} {x y : Rat}
theorem Scale.mono (h : Scale d k) (hl : k ≤ l) : Scale d l :=
  ⟨h.pos,Nat.le_trans h.small (Nat.pow_le_pow_right (by decide) hl)⟩

theorem Scale.mul (h : Scale d k) (g : Scale e l) : Scale (d*e) (k+l) :=
  ⟨Nat.mul_pos h.pos g.pos,by rw [Nat.pow_add]; exact Nat.mul_le_mul h.small g.small⟩

theorem Scale.one : Scale 1 0 := ⟨by decide,by decide⟩
theorem Scale.two : Scale 2 1 := ⟨by decide,by decide⟩
theorem Scale.den (x : Rat) : Scale x.den (rsize x) :=
  ⟨x.den_pos,pow_bound (by unfold rsize; omega)⟩

namespace OnGrid
theorem zero (d k : Nat) : OnGrid d k 0 :=
  ⟨0,Nat.zero_le _,by rw [Rat.zero_mul,Rat.intCast_zero]⟩

theorem self (x : Rat) : OnGrid x.den (rsize x) x := by
  refine ⟨x.num,pow_bound (by unfold rsize; omega),?_⟩
  have h := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
  exact (congrArg (fun q : Rat => q*(x.den:Rat)) h.symm).trans
    (Rat.div_mul_cancel (fun e => x.den_nz (Rat.natCast_eq_zero_iff.mp e)))

theorem mono (h : OnGrid d k x) (he : k ≤ l) : OnGrid d l x := by
  obtain ⟨z,hz,hu⟩ := h
  exact ⟨z,Nat.le_trans hz (Nat.pow_le_pow_right (by decide) he),hu⟩

theorem small (h : OnGrid d k x) (hd : Scale d k) :
    x.num.natAbs ≤ 2^k ∧ x.den ≤ 2^k := by
  obtain ⟨z,hz,hu⟩ := h
  have he : mkRat z d = x := by
    rw [← Rat.divInt_ofNat,Rat.divInt_eq_div,Rat.intCast_natCast,←hu]
    exact Rat.mul_div_cancel (fun e => Nat.ne_of_gt hd.pos (Rat.natCast_eq_zero_iff.mp e))
  cases x with
  | mk' a b hn hc =>
    obtain ⟨w,hw,ha,hb⟩ := Rat.mkRat_num_den (Nat.ne_of_gt hd.pos) he
    rw [ha,Int.natAbs_mul,Int.natAbs_natCast] at hz
    exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hw)) hz,
      Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hw)) (hb ▸ hd.small : b*w ≤ 2^k)⟩

theorem bits (h : OnGrid d k x) (hd : Scale d k) : rsize x ≤ k+k+4 :=
  Nat.add_le_add_right (Nat.add_le_add (log_le_pow (h.small hd).1) (log_le_pow (h.small hd).2)) _

theorem enlarge (h : OnGrid d k x) (g : Scale e l) : OnGrid (d*e) (k+l) x := by
  obtain ⟨z,hz,hu⟩ := h
  refine ⟨z*(e:Int),?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_add]
    exact Nat.mul_le_mul hz g.small
  · rw [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul,← Rat.mul_assoc,hu]

theorem extend (h : OnGrid d k x) (g : Scale e l) : OnGrid (e*d) (l+k) x := by
  rw [Nat.mul_comm,Nat.add_comm]
  exact h.enlarge g

theorem neg (h : OnGrid d k x) : OnGrid d k (-x) := by
  obtain ⟨z,hz,hu⟩ := h
  exact ⟨-z,by simpa using hz,by rw [Rat.neg_mul,hu,Rat.intCast_neg]⟩

theorem add (h : OnGrid d k x) (g : OnGrid d k y) : OnGrid d (k+1) (x+y) := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := g
  refine ⟨a+b,Nat.le_trans (Int.natAbs_add_le _ _) ?_,?_⟩
  · rw [Nat.pow_succ]; omega
  · rw [Rat.add_mul,hx,hy,Rat.intCast_add]

theorem sub (h : OnGrid d k x) (g : OnGrid d k y) : OnGrid d (k+1) (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : OnGrid d k x) (g : OnGrid e l y) : OnGrid (d*e) (k+l) (x*y) := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := g
  refine ⟨a*b,?_,?_⟩
  · rw [Int.natAbs_mul,Nat.pow_add]; exact Nat.mul_le_mul ha hb
  rw [Rat.intCast_mul,← hx,← hy,Rat.natCast_mul]
  rw [Rat.mul_assoc,Rat.mul_comm y,Rat.mul_assoc (d:Rat),Rat.mul_comm (e:Rat) y,← Rat.mul_assoc]
end OnGrid
end ConstrainedForest.PT

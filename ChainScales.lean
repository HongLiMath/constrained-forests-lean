import LossUnion
/-! Exact arithmetic at the prescribed dyadic scales. No evaluation
of the reciprocal chain length or the much larger arity bound. -/
set_option autoImplicit false
namespace ConstrainedForest

def squareK := halfPow (100*(220000+1440)*2)
theorem squareK_eq : squareK = κ^2 := hp_mul _ _
theorem squareK_pos : 0 < squareK := hp_pos _
theorem xi_pos : 0 < ξ := hp_pos _
theorem squareK_le : squareK ≤ ξ :=
  hp_anti (by decide +kernel : 220000 ≤ 100*(220000+1440)*2)
theorem xi_bound : 100*ξ ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 7 ≤ 220000 by decide +kernel))
      (by decide +kernel : (0:Rat) ≤ 100)) (by decide +kernel)

theorem chain_margin : 1000000000*ν ≤ squareK*ξ := by
  have hx := Rat.mul_nonneg (Rat.le_of_lt squareK_pos) (Rat.le_of_lt xi_pos)
  have ht := Rat.mul_le_mul_of_nonneg_right
    (show 1000000000*halfPow 30 ≤ 1 by decide +kernel) hx
  have he : halfPow 30*(squareK*ξ) = halfPow (30+(100*(220000+1440)*2+220000)) := by
    rw [hp_add 30,hp_add (100*(220000+1440)*2)]; rfl
  rw [Rat.one_mul,Rat.mul_assoc,he] at ht
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 30+(100*(220000+1440)*2+220000) ≤ 100*(220000+1440)*4 by decide +kernel))
      (by decide +kernel)) ht

theorem chain_numbers {l x v k : Rat} (hl : l*x=1) (hx : 0 < x) (hs : 100*x ≤ 1)
    (hv : 0 < v) (hk : 1000000000*v ≤ k*x) :
    100 ≤ l ∧ (2*l+12)*v ≤ k ∧ 10000000*(l+10)*v ≤ k := by
  have hm : 100 ≤ l := Rat.le_of_mul_le_mul_right (by rw [hl]; exact hs) hx
  have hn : 0 ≤ l := by grind
  have ht := Rat.mul_le_mul_of_nonneg_right hk hn
  rw [Rat.mul_assoc k x l,Rat.mul_comm x l,hl,Rat.mul_one] at ht
  have := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hv)
  exact ⟨hm,by grind,by grind⟩

theorem chain_bounds : (100:Rat) ≤ chainSize ∧ (2*(chainSize:Rat)+12)*ν ≤ squareK ∧
    10000000*((chainSize:Rat)+10)*ν ≤ squareK :=
  chain_numbers chainSize_eq xi_pos xi_bound nu_pos chain_margin

theorem chain_long : 100 ≤ chainSize :=
  Rat.natCast_le_natCast.mp chain_bounds.1

theorem chain_tails : 10000000*((chainSize:Rat)+10)*ν ≤ ξ :=
  Rat.le_trans chain_bounds.2.2 squareK_le

theorem nu_square : ν ≤ squareK :=
  hp_anti (by decide +kernel : 100*(220000+1440)*2 ≤ 100*(220000+1440)*4)

end ConstrainedForest

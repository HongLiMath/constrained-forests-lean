import PriceSeries
/-! An earlier occupied bin is either beyond a full buffer or has
lost at least eight blocks of resolution. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
variable {q : Phase} {i j : Int}

theorem previous_no_reset (hr : buffer q j = false) (hi : i ≤ j)
    (hg : j-i ≤ 4*(L₂:Int)) : (offset q i : Int) = offset q j + (j-i) := by
  have hj := (regular_iff _ _).mp hr
  have hn : (offset q j : Int)+(j-i) < (n₂:Int) := by unfold n₂; omega
  have hh := rotate_val (j-i) (rotate (-j) q)
  rw [rotate_add,show -j+(j-i) = -i by omega] at hh
  change (offset q i : Int) = ((offset q j:Int)+(j-i)) % (n₂:Int) at hh
  rw [Int.emod_eq_of_lt (by omega) hn] at hh
  exact hh

theorem lost_steps {x y : Nat} (h : x+L₂ ≤ y+18) : x/T₂+8*B₀ ≤ y/T₂ := by
  have hl : 8*B₀*T₂+18 ≤ L₂ := by decide +kernel
  apply (Nat.le_div_iff_mul_le T_pos).mpr
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self x T₂
  omega
theorem earlier_resolution (hr : buffer q j = false)
    (hi : i + (resolution q j : Int) ≤ j+18) (hg : j-i ≤ 4*(L₂:Int)) :
    resolution q i + 8*B₀ ≤ resolution q j := by
  have hj := regular_case hr
  have hL : L₂/2 + 8*B₀ ≤ L₂ := by decide +kernel
  have h0 : 18 ≤ L₂ := by decide +kernel
  cases he : buffer q i with
  | true => rw [buffer_case he]; omega
  | false =>
    have ha := regular_case he
    have hb := previous_no_reset hr (i:=i) (by omega) hg
    have hd := lost_steps (x:=offset q j) (y:=offset q i) (by omega)
    omega

theorem density_series {xs : List Rat} (h : GridPrices q xs) (hr : buffer q j = false)
    (hi : ∀ p ∈ xs, bin p + (resolution q j : Int) ≤ j+18) :
    rs xs id ≤ twoZ (j+20-8*(B₀:Int)) + twoZ (j+2-2*(L₂:Int)) := by
  let f := fun p => decide (j-bin p ≤ 4*(L₂:Int))
  rw [rs_parts xs f]
  have ha := (h.filtered f).series (j:=j+18-(resolution q j:Int))
      (k:=(resolution q j:Int)-8*(B₀:Int))
      (fun p hp => by have := hi p (List.mem_filter.mp hp).1; omega)
      (fun p hp => by
        obtain ⟨he,hg⟩ := List.mem_filter.mp hp
        have := earlier_resolution hr (hi p he) (of_decide_eq_true hg)
        omega)
  have hb := (h.filtered fun p => !f p).series (j:=j-4*(L₂:Int)) (k:=2*(L₂:Int))
      (fun p hp => by
        have hh : ¬ j-bin p ≤ 4*(L₂:Int) := by simpa [f] using (List.mem_filter.mp hp).2
        omega)
      (fun p _ => by have := (resolution_bounds q (bin p)).2; omega)
  rw [show j+18-(resolution q j:Int)+((resolution q j:Int)-8*(B₀:Int))+2 =
      j+20-8*(B₀:Int) by omega] at ha
  rw [show j-4*(L₂:Int)+2*(L₂:Int)+2 = j+2-2*(L₂:Int) by omega] at hb
  exact price_add ha hb
end ConstrainedForest.Rounding

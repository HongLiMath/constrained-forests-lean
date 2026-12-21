import BinGrid
/-! Only two consecutive dyadic bins can contribute at a given radius. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding

structure GridPrices (q : Phase) (xs : List Rat) : Prop where
  unique : xs.Nodup
  price : ∀ p ∈ xs, IsPrice q p

def activeBand (t p : Rat) := decide (p/16 ≤ t ∧ t < p/8)
def density (xs : List Rat) (t : Rat) := 1+32*rs xs (fun p => ind (activeBand t p))
def crowded := twoZ ((2*L₂:Nat):Int)
def densityCap := twoZ (((2*L₂:Nat):Int)+10)
theorem crowded_pos : 0 < crowded := twoZ_pos _
theorem crowded_one : 1 ≤ crowded := twoZ_mono (i:=0) (by omega)
theorem cap_value : densityCap = 1024*crowded := by
  rw [densityCap,twoZ_add,show twoZ 10 = 1024 by decide +kernel,Rat.mul_comm]; rfl
theorem cap_one : 1 ≤ densityCap := twoZ_mono (i:=0) (by omega)
theorem cap_pos : 0 < densityCap := twoZ_pos _

theorem band_width (p : Rat) : p/16 * 16 = p ∧ p/8 * 8 = p :=
  ⟨Rat.div_mul_cancel (by decide),Rat.div_mul_cancel (by decide)⟩
theorem band_position {p : Rat} (hp : 0 ≤ p) :
    0 ≤ p/16 ∧ p/16 ≤ p/8 ∧ p/8 - p/16 = p/16 := by
  have := band_width p; grind
theorem active_bin {q : Phase} {t p : Rat} (hp : IsPrice q p) (ht : activeBand t p = true) :
    bin p = decade (8*t) ∨ bin p = decade (8*t)+1 := by
  have hb := of_decide_eq_true ht
  have hc := band_width p
  have hd := hp.pos
  have he := decade_bounds (show 0 < 8*t by grind)
  have hh := hp.data.range
  unfold baseTwo at he
  have hl : ¬ bin p < decade (8*t) := by
    intro h
    have := twoZ_gap h; grind
  have hu : ¬ decade (8*t)+1 < bin p := by
    intro h
    have hf := twoZ_gap h
    rw [twoZ_succ] at hf
    grind
  omega

variable {q : Phase} {xs : List Rat}
namespace GridPrices
variable (h : GridPrices q xs)
include h
theorem filtered (f : Rat → Bool) : GridPrices q (xs.filter f) :=
  ⟨h.unique.sublist List.filter_sublist,fun p hp => h.price p (List.mem_filter.mp hp).1⟩
theorem size {j : Int} (he : ∀ p ∈ xs, bin p = j) :
    (xs.length:Rat) ≤ twoZ (resolution q j : Int) := by
  rw [twoZ_nat]
  apply Rat.natCast_le_natCast.mpr
  rw [← rack_length j]
  apply nodup_size h.unique
  intro p hp
  have hf := (h.price p hp).data.grid
  rw [he p hp] at hf
  exact hf
theorem active_size (t : Rat) : rs xs (fun p => ind (activeBand t p)) ≤ crowded+crowded := by
  rw [rs_ind]
  let j := decade (8*t)
  let S := fun i => rack i (resolution q i)
  have hl : (xs.filter (activeBand t)).length ≤ (S j ++ S (j+1)).length := by
    apply nodup_size (h.filtered _).unique
    intro p hp
    obtain ⟨hx,ht⟩ := List.mem_filter.mp hp
    have hf := (h.price p hx).data.grid
    rcases active_bin (h.price p hx) ht with ha|ha <;> rw [ha] at hf
    · exact List.mem_append_left _ hf
    · exact List.mem_append_right _ hf
  have hm := Rat.natCast_le_natCast.mpr hl
  unfold S at hm
  rw [List.length_append,rack_length,rack_length,Rat.natCast_add,← twoZ_nat,← twoZ_nat] at hm
  have hh : ∀ i : Int, twoZ (resolution q i : Int) ≤ crowded :=
    fun i => twoZ_mono (Int.ofNat_le.mpr (resolution_bounds q i).2)
  exact Rat.le_trans hm (price_add (hh _) (hh _))
theorem density_bound (t : Rat) : density xs t ≤ densityCap := by
  rw [density,cap_value]
  exact (show ∀ n x : Rat, 1 ≤ n → x ≤ n+n → 1+32*x ≤ 1024*n by intros; grind)
    _ _ crowded_one (h.active_size t)
end GridPrices
end ConstrainedForest.Rounding

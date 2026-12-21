import GreenEnds
/-! Counting coarse prices. Right endpoints belong to the bin on
their left, including a price which is exactly a power of two. -/
set_option autoImplicit false
namespace ConstrainedForest

theorem nodup_size {α : Type} [DecidableEq α] {xs ys : List α} (hn : xs.Nodup)
    (hs : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := hs x List.mem_cons_self
    have hp := List.length_pos_of_mem hx
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hn
    have he := ih (ys:=ys.erase x) hb (fun a h => (List.mem_erase_of_ne
      (show a ≠ x from fun e => ha (e ▸ h))).mpr (hs a (List.mem_cons_of_mem _ h)))
    rw [List.length_erase_of_mem hx] at he
    rw [List.length_cons]; omega

namespace Rounding

def rack (j : Int) (k : Nat) :=
  let N := 2^k
  (List.range N).map (fun i : Nat => (((N:Int)+i+1:Int):Rat)*(twoZ j * halfPow k))

theorem rack_length (j : Int) (k : Nat) : (rack j k).length = 2^k := by
  simp only [rack,List.length_map,List.length_range]

theorem rack_mem {j : Int} {k : Nat} {a : Int} {p : Rat}
    (he : p = (a:Rat)*(twoZ j * halfPow k)) (hl : twoZ j < p) (hr : p ≤ 2*twoZ j) :
    p ∈ rack j k := by
  let N : Nat := 2^k
  let u := twoZ j * halfPow k
  have hu : 0 < u := Rat.mul_pos (twoZ_pos _) (hp_pos _)
  have hc : ((N:Int):Rat)*u = twoZ j := by
    rw [Rat.intCast_natCast]; unfold u N
    rw [Rat.mul_comm (twoZ j),← Rat.mul_assoc,hp_recip,Rat.one_mul]
  have hc' : (((N:Int)+N:Int):Rat)*u = 2*twoZ j := by
    rw [Rat.intCast_add,Rat.add_mul,hc]; grind
  have ha : (N:Int) < a := Rat.intCast_lt_intCast.mp
    (Rat.lt_of_mul_lt_mul_right (by rw [hc,← he]; exact hl) (Rat.le_of_lt hu))
  have hb : a ≤ (N:Int)+N := Rat.intCast_le_intCast.mp
    (Rat.le_of_mul_le_mul_right (by rw [hc',← he]; exact hr) hu)
  let i := (a-N-1).toNat
  have hi : i ∈ List.range N := List.mem_range.mpr (by unfold i; omega)
  refine List.mem_map.mpr ⟨i,hi,?_⟩
  change (((N:Int)+i+1:Int):Rat)*u = p
  rw [show (N:Int)+i+1 = a by unfold i; omega]
  exact he.symm

def InBin (q : Phase) (j : Int) (p : Rat) :=
  ∃ x : Rat, 0 < x ∧ decade x = j ∧ coarse q x = p
def IsPrice (q : Phase) (p : Rat) := ∃ j, InBin q j p
def bin (p : Rat) := if baseTwo p = p then decade p-1 else decade p

variable {q : Phase} {j : Int} {p : Rat}
theorem InBin.range (h : InBin q j p) : twoZ j < p ∧ p ≤ 2*twoZ j := by
  obtain ⟨x,hx,rfl,rfl⟩ := h
  exact ⟨right_strict _ hx,(coarse_bound _ hx).2.2⟩
theorem InBin.index (h : InBin q j p) : bin p = j := by
  obtain ⟨hl,hr⟩ := h.range
  have hp := lt_lt (twoZ_pos j) hl
  obtain ⟨ha,hb⟩ := decade_bounds hp
  unfold baseTwo at ha hb
  have lo : j ≤ decade p := by
    apply Classical.byContradiction; intro h'
    exact Rat.not_lt.mpr (twoZ_gap (show decade p < j by omega)) (lt_lt hl hb)
  unfold bin baseTwo
  split
  next he =>
    have ht : j < decade p := by
      apply Classical.byContradiction; intro hn
      rw [show decade p = j by omega] at he
      exact Rat.not_lt.mpr (show p ≤ twoZ j by rw [he]; exact Rat.le_refl) hl
    have hu : ¬ j+1 < decade p := by
      intro hu
      have hd := twoZ_gap hu
      rw [twoZ_succ] at hd
      have := twoZ_pos j
      grind
    omega
  next he =>
    have hu : ¬ j < decade p := fun hu =>
      he (Rat.le_antisymm ha (Rat.le_trans hr (twoZ_gap hu)))
    omega
theorem InBin.grid (h : InBin q j p) : p ∈ rack j (resolution q j) := by
  obtain ⟨hl,hr⟩ := h.range
  obtain ⟨x,hx,rfl,rfl⟩ := h
  apply rack_mem (a:=digit (resolution q (decade x)) 1 x) _ hl hr
  rw [coarse,if_pos hx]; rfl

theorem IsPrice.pos (h : IsPrice q p) : 0 < p :=
  let ⟨j,hj⟩ := h
  lt_lt (twoZ_pos j) hj.range.1
theorem IsPrice.data (h : IsPrice q p) : InBin q (bin p) p := by
  obtain ⟨_,hj⟩ := h
  rw [hj.index]; exact hj
end Rounding
end ConstrainedForest

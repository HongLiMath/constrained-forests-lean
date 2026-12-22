import TwoSteps
/-! Leaf and branch counts for the explicit tree. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V : List α} {T : Graph α} {v : α}

def count (V : List α) (p : α → Bool) := rs V (fun i => ind (p i))
def volume (V : List α) (T : Graph α) (p : α → Bool) :=
  rs V fun i => ind (p i)*(degree T i:Rat)
omit [DecidableEq α] in
theorem count_card (V : List α) (p : α → Bool) :
    count V p = ((V.filter p).length:Rat) := rs_ind _ _
omit [DecidableEq α] in
theorem count_nn (V : List α) (p : α → Bool) : 0 ≤ count V p :=
  rs_nonneg fun _ _ => ind_nonneg _
omit [DecidableEq α] in
theorem count_mono {p r : α → Bool} (h : ∀ x ∈ V, p x = true → r x = true) :
    count V p ≤ count V r := rs_mono fun _ hi => ind_mono (h _ hi)
omit [DecidableEq α] in
theorem count_union (V : List α) (p r : α → Bool) :
    count V (fun x => p x || r x) ≤ count V p + count V r := by
  unfold count
  rw [← rs_add]
  apply rs_mono
  intro i _
  dsimp only
  cases p i <;> cases r i <;> decide +kernel
theorem special_unit {d : Nat} (h : 0 < d) :
    ind (decide (d ≠ 2)) ≤ 2*ind (decide (d=1))+((d:Rat)-2) := by
  by_cases hd : d=1
  · subst d; decide +kernel
  by_cases he : d=2
  · subst d; decide +kernel
  have ht : (3:Rat) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  simp [hd,he]
  grind

namespace Tree
variable (t : Tree V T)
include t
theorem handshake : rs V (fun v => (degree T v:Rat)) = 2*(T.length:Rat) := by
  simp only [← degree_sum]
  rw [rs_swap V T (fun v e => ind (hit v e))]
  rw [rs_congr (g:=fun _ => 2) (fun _ he => count_hit t.unique (t.support _ he) (t.nonloop he)),
    rs_const,Rat.mul_comm]

theorem balance : rs V (fun v => (degree T v:Rat)-2) = -2 := by
  rw [rs_sub,t.handshake,rs_const,← t.size,Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem has_incident (hn : 2 ≤ V.length) (hv : v ∈ V) : ∃ i ∈ T, hit v i = true := by
  apply Classical.byContradiction
  intro hh
  have hs : Stable T (fun x => decide (x=v)) := by
    intro e he
    exact Classical.byContradiction fun hd =>
      hh ⟨e,he,(spike_cross v (t.nonloop he)).mp hd⟩
  have hc := t.connected _ hs
  have he : V.filter (fun x => decide (x=v)) = V :=
    List.filter_eq_self.mpr (fun x hx => (hc x hx _ hv).trans (by simp))
  have ht := singleton_count t.unique hv
  rw [he] at ht
  omega

theorem positive_degrees (hn : 2 ≤ V.length) (hv : v ∈ V) : 0 < degree T v := by
  obtain ⟨i,hi,hx⟩ := t.has_incident hn hv
  exact List.length_pos_of_mem (mem_around.mpr ⟨hi,hx⟩)

theorem special_count (hn : 2 ≤ V.length) :
    count V (special T) + 2 ≤ 2*(leaves V T:Rat) := by
  have he : count V (special T) ≤
      rs V (fun v => 2*ind (leaf T v)+((degree T v:Rat)-2)) :=
    rs_mono (fun _ hv => special_unit (t.positive_degrees hn hv))
  rw [rs_add,rs_smul,t.balance,rs_ind] at he
  unfold leaves
  grind

theorem volume_split (hn : 2 ≤ V.length) (p : α → Bool) :
    volume V T p ≤ 2*count V p + (leaves V T:Rat) := by
  have he : volume V T p ≤ rs V (fun v =>
      2*ind (p v)+((degree T v:Rat)-2)+ind (leaf T v)) := by
    apply rs_mono
    intro v hv
    · have hh := t.positive_degrees hn hv
      cases p v
      · unfold leaf
        by_cases h1 : degree T v=1
        · rw [h1]; decide +kernel
        have hx' : (2:Rat) ≤ degree T v := by exact_mod_cast (show 2 ≤ degree T v by omega)
        simp [h1]; grind
      · have := ind_nonneg (leaf T v)
        simp; grind
  rw [rs_add,rs_add,rs_smul,t.balance,rs_ind V (leaf T)] at he
  unfold count leaves
  grind

theorem special_volume (hn : 2 ≤ V.length) :
    volume V T (special T) ≤ 4*(leaves V T:Rat) := by
  have he : volume V T (special T) = rs V (fun v => 2*ind (special T v)+((degree T v:Rat)-2)) := by
    apply rs_congr
    intro v _
    unfold special
    by_cases hd : degree T v=2
    · rw [hd]; decide +kernel
    simp [hd]; grind
  rw [rs_add,rs_smul,t.balance] at he
  have := t.special_count hn
  unfold count at this
  grind
end Tree
end ConstrainedForest.FG

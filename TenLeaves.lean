import NeighborTally
/-! The two layers around exceptional vertices have at most four
times the leaf count each. Together with leaves and branches, at
most ten times the leaf count can fail the two degree tests. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] {V : List α} {T G : Graph α} {v : α}
theorem boundary1_iff : boundary1 V T v = true ↔
    degree T v = 2 ∧ nextTo V T (special T) v = true := by simp [boundary1,special]
theorem boundary2_iff : boundary2 V T v = true ↔
    degree T v = 2 ∧ boundary1 V T v = false ∧ nextTo V T (boundary1 V T) v = true := by
  simp [boundary2,special,and_assoc]
namespace Tree
variable (t : Tree V T)
include t
theorem first_bound : count V (boundary1 V T) ≤ volume V T (special T) := by
  exact Rat.le_trans (between_lower (q:=special T) (fun _ _ hh => (boundary1_iff.mp hh).2))
    (by rw [between_rev]; exact t.upper_between _ _)

theorem second_bound : count V (boundary2 V T) ≤ count V (boundary1 V T) := by
  apply Rat.le_trans (between_lower (q:=boundary1 V T) (fun _ _ hh => (boundary2_iff.mp hh).2.2))
  rw [between_rev]
  apply rs_mono
  intro x _
  cases hx : boundary1 V T x with
  | false => simp [Rat.le_refl]
  | true =>
    obtain ⟨hd,he⟩ := boundary1_iff.mp hx
    have hn := next_lower V T (special T) x
    rw [he,ind_true] at hn
    have hh : ∀ i ∈ V, special T i = true → boundary2 V T i = false := by
      intro i _ hi
      simp [boundary2,hi]
    have ht := t.next_disjoint hh x
    rw [hd,Rat.natCast_ofNat] at ht
    rw [ind_true,Rat.one_mul]
    grind

theorem irregular_count (hn : 2 ≤ V.length) :
    count V (fun v => !plain V T v) ≤ 10*(leaves V T:Rat) := by
  have ht : count V (fun v => !plain V T v) ≤
      count V (special T) + count V (boundary1 V T) + count V (boundary2 V T) := by
    unfold count
    rw [← rs_add,← rs_add]
    apply rs_mono
    intro v _
    dsimp only [plain]
    cases special T v <;> cases boundary1 V T v <;> cases boundary2 V T v <;> decide +kernel
  have := t.special_count hn
  have := t.special_volume hn
  have := t.first_bound
  have := t.second_bound
  grind
end Tree

def regular (V : List α) (G T : Graph α) (v : α) :=
  decide (degree T v = 2) && V.all fun u => decide (v ≠ u → Adj G v u → Adj T v u)

theorem regular_iff : regular V G T v = true ↔
    degree T v = 2 ∧ ∀ u ∈ V, v ≠ u → Adj G v u → Adj T v u := by
  simp only [regular,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]

theorem Maximal.ten (h : Maximal V G T) (hg : Supported V G) (hn : 2 ≤ V.length) :
    count V (fun v => !regular V G T v) ≤ 10*(leaves V T:Rat) := by
  apply Rat.le_trans _ (h.tree.irregular_count hn)
  apply count_mono
  intro i _ hi
  cases hp : plain V T i with
  | false => rfl
  | true =>
    have he := (regular_iff (G:=G) (T:=T) (V:=V) (v:=i)).mpr
      ⟨(plain_iff.mp hp).1,fun _ _ hn ha => h.plain_edges hg hp ha hn⟩
    simp [he] at hi
end ConstrainedForest.FG
#print axioms ConstrainedForest.FG.Maximal.ten

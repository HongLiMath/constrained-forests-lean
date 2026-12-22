import TreeHandshake
/-! Oriented counts of neighbors between arbitrary subsets.
The computation works on the given finite vertex list. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (V : List α) (T : Graph α)
def nextCount (p : α → Bool) (v : α) :=
  rs V fun x => ind (decide (Adj T v x) && p x)
def between (p q : α → Bool) := rs V fun x => ind (p x) * nextCount V T q x
variable {V T} {p q : α → Bool} {v x : α}
theorem next_nn (V : List α) (T : Graph α) (p : α → Bool) (v : α) :
    0 ≤ nextCount V T p v := rs_nonneg fun _ _ => ind_nonneg _
theorem next_lower (V : List α) (T : Graph α) (p : α → Bool) (v : α) :
    ind (nextTo V T p v) ≤ nextCount V T p v := any_count V _

theorem between_rev (V : List α) (T : Graph α) (p q : α → Bool) :
    between V T p q = between V T q p := by
  simp only [between,nextCount,← rs_smul]
  rw [rs_swap V V (fun x y => ind (p x)*ind (decide (Adj T x y) && q y))]
  apply rs_congr
  intro y _
  apply rs_congr
  intro x _
  have he : Adj T x y = Adj T y x := propext ⟨Adj.symm,Adj.symm⟩
  rw [show decide (Adj T x y) = decide (Adj T y x) by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,he]]
  cases p x <;> cases q y <;> cases decide (Adj T y x) <;> decide +kernel

theorem between_lower (h : ∀ v ∈ V, p v = true → nextTo V T q v = true) :
    count V p ≤ between V T p q := by
  apply rs_mono
  intro i hi
  cases he : p i with
  | false => rw [ind_false,Rat.zero_mul]; exact Rat.le_refl
  | true =>
    have hu := next_lower V T q i
    rw [h i hi he] at hu
    rw [ind_true,Rat.one_mul]
    exact hu

namespace Tree
variable (t : Tree V T)
include t
theorem neighbor_tally (v x : α) :
    rs (around T v) (fun e => ind (decide (opposite v e=x))) = ind (decide (Adj T v x)) := by
  have ht : ∀ e ∈ around T v, Adj T v (opposite v e) :=
    fun _ he => adj_of_hit (mem_around.mp he).1 (mem_around.mp he).2
  by_cases ha : Adj T v x
  · obtain ⟨i,hi,hv,hx⟩ := ha.incident
    have hn := t.no_self ha
    have he : opposite v i = x := by
      rw [hit_iff] at hv hx
      unfold opposite; grind
    have hm := mem_around.mpr ⟨hi,hv⟩
    have hd : (around T v).Nodup := t.distinct.sublist List.filter_sublist
    rw [rs_single hd hm]
    · simp [he,ha]
    · intro j hj hj'
      have hne : opposite v j ≠ x := by
        intro hh
        exact hj' (t.simple (mem_around.mp hj).1 hi (mem_around.mp hj).2 hv (hh.trans he.symm))
      simp [hne]
  · rw [decide_eq_false ha,ind_false]
    apply rs_eq_zero
    intro j hj
    have hn : opposite v j ≠ x := by intro he; rw [← he] at ha; exact ha (ht j hj)
    simp [hn]

theorem degree_neighbors (v : α) :
    rs V (fun x => ind (decide (Adj T v x))) = (degree T v:Rat) := by
  simp only [← t.neighbor_tally v]
  rw [rs_swap V (around T v) (fun x e => ind (decide (opposite v e=x)))]
  have hu : ∀ e ∈ around T v, rs V (fun x => ind (decide (opposite v e=x))) = 1 := by
    intro e he
    obtain ⟨hi,hv⟩ := mem_around.mp he
    rw [rs_single t.unique ((adj_of_hit hi hv).vertices t.support).2]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
  rw [rs_congr hu,rs_const,Rat.mul_one]
  rfl

theorem next_upper (p : α → Bool) (v : α) : nextCount V T p v ≤ (degree T v:Rat) := by
  rw [← t.degree_neighbors]
  exact rs_mono fun _ _ => ind_mono (fun he => (Bool.and_eq_true _ _ |>.mp he).1)

theorem next_disjoint (h : ∀ x ∈ V, p x = true → q x = false) (v : α) :
    nextCount V T p v + nextCount V T q v ≤ (degree T v:Rat) := by
  rw [← t.degree_neighbors,nextCount,nextCount,← rs_add]
  apply rs_mono
  intro x hx
  dsimp only
  have := h x hx
  cases hp : p x <;> cases hq : q x <;> cases decide (Adj T v x) <;> first | decide +kernel | grind

theorem upper_between (p q : α → Bool) : between V T p q ≤ volume V T p :=
  rs_mono fun _ _ => Rat.mul_le_mul_of_nonneg_left (t.next_upper q _) (ind_nonneg _)
end Tree
end ConstrainedForest.FG

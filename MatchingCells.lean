import CheapExit
/-! A matching partitions the vertex list into two-vertex cells and
unmatched singletons. Every incidence is recovered from the cells. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type}

theorem length_pair {ys : List β} (h : ys.length = 2) : ∃ a b, ys = [a,b] := by
  match ys with
  | [] => contradiction
  | [_] => simp at h
  | [a,b] => exact ⟨a,b,rfl⟩
  | _::_::_::_ => simp at h

theorem rat_card_eq {n m : Nat} (h : (n:Rat) = m) : n=m :=
  Nat.le_antisymm (Rat.natCast_le_natCast.mp (by rw [h]; exact Rat.le_refl))
    (Rat.natCast_le_natCast.mp (by rw [h]; exact Rat.le_refl))

theorem single_hit {xs : List α} {p : α → Bool} {i j : α}
    (h : rs xs (fun e => ind (p e)) ≤ 1) (hi : i ∈ xs) (hj : j ∈ xs)
    (hu : p i = true) (hv : p j = true) : i=j := by
  rw [rs_ind] at h
  have hs : (xs.filter p).length ≤ 1 := Rat.natCast_le_natCast.mp h
  have hi' := List.mem_filter.mpr ⟨hi,hu⟩
  have hj' := List.mem_filter.mpr ⟨hj,hv⟩
  generalize xs.filter p = ys at hs hi' hj'
  match ys with
  | [] => contradiction
  | [_] => exact (List.mem_singleton.mp hi').trans (List.mem_singleton.mp hj').symm
  | _::_::_ => simp at hs

namespace Matching
variable (m : List α) (V : List β) (hit : α → β → Bool)
def endsOf (e : α) := V.filter (hit e)
def alone := V.filter (fun v => !m.any fun i => hit i v)
def cells := m.map (endsOf V hit) ++ (alone m V hit).map (fun v => [v])

structure On (m : List α) (V : List β) (hit : α → β → Bool) : Prop where
  unique : V.Nodup
  edges : m.Nodup
  two : ∀ e ∈ m, ends V hit e = 2
  degree : ∀ v ∈ V, rs m (fun i => ind (hit i v)) ≤ 1

variable {m V hit} {i j : α} {v : β}
@[simp] theorem mem_ends : v ∈ endsOf V hit i ↔ v ∈ V ∧ hit i v = true := List.mem_filter
@[simp] theorem mem_alone : v ∈ alone m V hit ↔ v ∈ V ∧ ∀ i ∈ m, hit i v = false := by
  simp [alone]

namespace On
variable (h : On m V hit)
include h
theorem length_ends (hi : i ∈ m) : (endsOf V hit i).length = 2 := by
  have ht := h.two _ hi
  rw [ends,rs_ind] at ht
  exact rat_card_eq (m:=2) ht

theorem pair (hi : i ∈ m) :
    ∃ a b, endsOf V hit i = [a,b] ∧ a ≠ b := by
  obtain ⟨a,b,he⟩ := length_pair (h.length_ends hi)
  have hn : (endsOf V hit i).Nodup := h.unique.sublist List.filter_sublist
  rw [he] at hn
  exact ⟨a,b,he,(List.nodup_cons.mp hn).1 ∘ (fun h => List.mem_singleton.mpr h)⟩

theorem unique_owner (hi : i ∈ m) (hj : j ∈ m)
    (hv : v ∈ endsOf V hit i) (hw : v ∈ endsOf V hit j) : i=j :=
  single_hit (h.degree v (mem_ends.mp hv).1) hi hj (mem_ends.mp hv).2 (mem_ends.mp hw).2

theorem count_one (hv : v ∈ V) :
    rs m (fun i => ind (hit i v)) = ind (m.any (fun i => hit i v)) := by
  apply Rat.le_antisymm _ (any_count m _)
  cases hh : m.any (fun i => hit i v) with
  | true => exact h.degree _ hv
  | false =>
    rw [rs_eq_zero]
    · exact Rat.le_refl
    · intro i hi
      have he := List.any_eq_false.mp hh _ hi
      simp [he]
end On
end Matching
end ConstrainedForest

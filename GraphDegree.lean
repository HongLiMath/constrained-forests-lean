import GraphBridge
/-! Degree and neighbor facts in a finite tree, counted on the
actual selected list of edges. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem nodup_of_erase {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : ∀ a ∈ xs, a ∉ xs.erase a) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := h x List.mem_cons_self
    rw [List.erase_cons_head] at ht
    refine List.nodup_cons.mpr ⟨ht,ih ?_⟩
    intro a ha hh
    have ne : x ≠ a := by rintro rfl; contradiction
    apply h a (List.mem_cons_of_mem _ ha)
    rw [List.erase_cons_tail (by simpa)]
    exact List.mem_cons_of_mem _ hh

namespace FG
variable {α : Type} [DecidableEq α] (T : Graph α) (v : α)
def hit (e : Edge α) := decide (v=e.1 ∨ v=e.2)
def opposite (e : Edge α) := if v=e.1 then e.2 else e.1
def around := T.filter (hit v)
def degree := (around T v).length
def leaf := decide (degree T v = 1)
def leaves (V : List α) (T : Graph α) := (V.filter (leaf T)).length
variable {T v} {V : List α} {e f : Edge α} {a b : α}
@[simp] theorem hit_iff : hit v e = true ↔ v=e.1 ∨ v=e.2 := decide_eq_true_iff
@[simp] theorem mem_around : e ∈ around T v ↔ e ∈ T ∧ hit v e = true := List.mem_filter
theorem hit_order (h : hit v e = true) :
    (v,opposite v e)=e ∨ (opposite v e,v)=e := by
  obtain ⟨x,y⟩ := e
  simp [hit,opposite] at h ⊢
  grind

theorem adj_of_hit (he : e ∈ T) (h : hit v e = true) : Adj T v (opposite v e) :=
  (hit_order h).imp (fun hh => by rw [hh]; exact he) (fun hh => by rw [hh]; exact he)

theorem Adj.incident (h : Adj T a b) : ∃ e ∈ T, hit a e = true ∧ hit b e = true := by
  rcases h with he | he
  · exact ⟨_,he,by simp,by simp⟩
  · exact ⟨_,he,by simp,by simp⟩

theorem degree_sum : rs T (fun i => ind (hit v i)) = (degree T v:Rat) := rs_ind T _
theorem degree_pos (h : Adj T v a) : 0 < degree T v := by
  obtain ⟨e,he,hh,_⟩ := h.incident
  exact List.length_pos_of_mem (mem_around.mpr ⟨he,hh⟩)
theorem degree_filter (h : degree T v = 2) :
    ∃ e f, around T v = [e,f] := length_pair h

namespace Tree
variable (t : Tree V T)
include t
theorem distinct : T.Nodup := nodup_of_erase (fun _ he => t.no_repetition he)
theorem no_self (he : Adj T a b) : a ≠ b := by
  rcases he with he|he
  · exact t.nonloop he
  · exact Ne.symm (t.nonloop he)
theorem hit_different (he : e ∈ T) (hh : hit a e = true) : opposite a e ≠ a :=
  Ne.symm (t.no_self (adj_of_hit he hh))
theorem simple (he : e ∈ T) (hf : f ∈ T) (ha : hit a e = true) (hb : hit a f = true)
    (h : opposite a e = opposite a f) : e=f := by
  obtain ⟨X,hx⟩ := t.bridge he
  have ht := hx.crosses
  apply Eq.symm
  apply (hx.only hf).mp
  rcases hit_order ha with h1|h1 <;> rcases hit_order hb with h2|h2 <;>
    rw [← h1] at ht <;> rw [← h2,← h] <;> first | exact ht | exact Ne.symm ht

theorem two_edges (h : degree T v = 2) :
    ∃ e f, e ∈ T ∧ f ∈ T ∧ e ≠ f ∧
      ∀ i ∈ T, hit v i = true ↔ i=e ∨ i=f := by
  obtain ⟨i,j,hij⟩ := degree_filter h
  have hd : (around T v).Nodup := t.distinct.sublist List.filter_sublist
  rw [hij] at hd
  have h1 : i ∈ around T v := by simp [hij]
  have h2 : j ∈ around T v := by simp [hij]
  refine ⟨i,j,(mem_around.mp h1).1,(mem_around.mp h2).1,by simpa using hd,?_⟩
  intro k hk
  have hw := mem_around (e:=k) (T:=T) (v:=v)
  rw [hij] at hw
  simpa [hk] using hw.symm
end Tree
end FG
end ConstrainedForest

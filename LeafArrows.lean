import Leftover
/-! Each partially released vertex points to one other vertex containing
neighbors for all of its surviving children. Self is the unused default. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} {β : Type}
theorem search_spec {V : List α} {p : α → Bool} (d : α) (h : ∃ a ∈ V, p a = true) :
    (V.find? p).getD d ∈ V ∧ p ((V.find? p).getD d) = true := by
  cases he : V.find? p with
  | none =>
    obtain ⟨a,ha,ht⟩ := h
    exact False.elim (List.find?_eq_none.mp he _ ha ht)
  | some a => exact ⟨List.mem_of_find?_eq_some he,List.find?_some he⟩

namespace FG
variable [DecidableEq α] (C : List (List α)) (G : Graph α) (f : List α → List α)
def outlet (A B : List α) := decide (A ≠ B) &&
    A.all fun a => decide (a ∈ f A) || B.any fun b => decide (Adj G a b)
def arrow (A : List α) := (C.find? (outlet G f A)).getD A

def retain (C R : List (List α)) := C.filter (fun A => decide (A ∉ R))
@[simp] theorem mem_retain {C R : List (List α)} {A : List α} :
    A ∈ retain C R ↔ A ∈ C ∧ A ∉ R := by simp [retain]
variable {C G f} {A B : List α} {a : α}
theorem outlet_iff : outlet G f A B = true ↔
    A ≠ B ∧ ∀ a ∈ A, a ∉ f A → ∃ b ∈ B, Adj G a b := by
  simp only [outlet,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,
    Bool.or_eq_true,List.any_eq_true]
  grind

theorem arrow_spec (h : ∃ B ∈ C, outlet G f A B = true) (ha : a ∈ A) (hn : a ∉ f A) :
    arrow C G f A ∈ C ∧ A ≠ arrow C G f A ∧ ∃ b ∈ arrow C G f A, Adj G a b := by
  have hs := search_spec A h
  have ht := outlet_iff.mp hs.2
  exact ⟨hs.1,ht.1,ht.2 _ ha hn⟩

theorem arrow_kept {R : List (List α)}
    (hi : Pointing.Independent (arrow C G f) R)
    (ho : ∀ A ∈ R, ∃ B ∈ C, outlet G f A B = true)
    (hr : A ∈ R) (ha : a ∈ A) (hn : a ∉ f A) :
    ∃ b ∈ (retain C R).flatten, Adj G a b := by
  obtain ⟨hm,he,b,hb,hg⟩ := arrow_spec (ho _ hr) ha hn
  have ht : arrow C G f A ∉ R := fun hx => hi _ hr _ hx he rfl
  exact ⟨b,List.mem_flatten.mpr ⟨_,mem_retain.mpr ⟨hm,ht⟩,hb⟩,hg⟩

end FG
end ConstrainedForest

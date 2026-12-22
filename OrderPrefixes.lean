import JointBounds
/-! Stable binary partitions turn an arbitrary nested family of events into simultaneous prefixes. -/
set_option autoImplicit false
namespace ConstrainedForest.PrefixLaw
open Kruskal
variable {α β : Type} {xs ys : List α} {V : List β} {p : β → α → Bool}
    {f w : α → Rat} {a b c x y z : Rat} {u : α} {q r : β} {m : Law α}

def line (xs : List α) (p : β → α → Bool) : List β → List α
  | [] => xs
  | q::V =>
    let ys := line xs p V
    ys.filter (p q) ++ ys.filter fun u => !p q u

theorem line_mem : u ∈ line xs p V ↔ u ∈ xs := by
  induction V with
  | nil => rfl
  | cons q V ih =>
    simp only [line,List.mem_append,List.mem_filter,ih]
    cases p q u <;> simp

theorem line_sum (xs : List α) (p : β → α → Bool) (V : List β) (w : α → Rat) :
    rs (line xs p V) w=rs xs w := by
  induction V with
  | nil => rfl
  | cons q V ih => rw [line,rs_append,←rs_parts,ih]

def Nested (xs : List α) (p : β → α → Bool) (V : List β) :=
  ∀ q ∈ V, ∀ r ∈ V, (∀ u ∈ xs, p q u=true → p r u=true) ∨
                         (∀ u ∈ xs, p r u=true → p q u=true)

def Initial (xs : List α) (h : α → Bool) :=
  xs.Pairwise (fun u v => h v=true → h u=true)

theorem order_all {R : α → α → Prop} (h : ∀ u ∈ xs, ∀ v ∈ xs, R u v) : xs.Pairwise R := by
  induction xs with
  | nil => exact .nil
  | cons u xs ih =>
    exact .cons (fun v hv => h u (by simp) v (by simp [hv]))
      (ih (fun v hv w hw => h v (by simp [hv]) w (by simp [hw])))

theorem initial (hn : Nested xs p V) (hq : q ∈ V) : Initial (line xs p V) (p q) := by
  induction V with
  | nil => contradiction
  | cons r V ih =>
    unfold Initial
    rw [line,List.pairwise_append]
    have both : Initial ((line xs p V).filter (p r)) (p q) ∧
        Initial ((line xs p V).filter fun u => !p r u) (p q) := by
      rcases List.mem_cons.mp hq with rfl|ht
      · constructor <;> apply order_all <;>
          intro u hu v hv hh
        · exact (List.mem_filter.mp hu).2
        · have hz := (List.mem_filter.mp hv).2
          simp [hh] at hz
      have hs := ih (fun a ha b hb => hn _ (by simp [ha]) _ (by simp [hb])) ht
      exact ⟨List.Pairwise.filter _ hs,List.Pairwise.filter _ hs⟩
    refine ⟨both.1,both.2,?_⟩
    intro u hu v hv ht
    obtain ⟨ha,hu⟩ := List.mem_filter.mp hu
    obtain ⟨hb,hv⟩ := List.mem_filter.mp hv
    rcases hn q hq r (by simp) with he|he
    · simp [he _ (line_mem.mp hb) ht] at hv
    exact he _ (line_mem.mp ha) hu
end ConstrainedForest.PrefixLaw

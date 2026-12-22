import PrefixCapacity
/-! Complete a subdistribution by one empty outcome. Remove zero entries without changing expectations. -/
set_option autoImplicit false
namespace ConstrainedForest.PrefixLaw
open Kruskal
variable {α β : Type} {xs ys : List α} {V : List β} {p : β → α → Bool}
    {f w : α → Rat} {a b c x y z : Rat} {u : α} {q r : β} {m : Law α}

def optional (m : Law α) : Law (List α) :=
  ⟨1-m.total,[]⟩ :: Law.push (m.filter fun i => decide (0 < i.prob)) (fun u => [u])

theorem optional_size (m : Law α) : (optional m).length ≤ m.length+1 := by
  rw [optional,List.length_cons,Law.push,List.length_map]
  exact Nat.succ_le_succ (List.length_filter_le _ _)

theorem optional_mem {i : Outcome (List α)} (hi : i ∈ optional m) :
    i.val=[] ∨ ∃ j ∈ m, i.val=[j.val] := by
  rcases List.mem_cons.mp hi with rfl|he
  · exact .inl rfl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  exact .inr ⟨j,(List.mem_filter.mp hj).1,rfl⟩

theorem optional_mean (hn : Nonnegative m Outcome.prob) (g : List α → Rat) :
    (optional m).mean g=(1-m.total)*g [] + m.mean (fun u => g [u]) := by
  rw [optional,Law.mean,rs_cons]
  change _ + Law.mean _ _=_
  rw [Law.mean_push,Law.mean,rs_filter]
  congr 1
  apply rs_congr
  intro i hi
  by_cases he : 0 < i.prob
  · simp [he]
  · simp [Rat.le_antisymm (Rat.not_lt.mp he) (hn i hi)]

theorem optional_valid (hn : Nonnegative m Outcome.prob) (ht : m.total < 1) :
    (optional m).Valid := by
  constructor
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (show ∀ x : Rat, x < 1 → 0 < 1-x by intros;grind) _ ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  · rw [←Law.mean_one,optional_mean hn,Law.mean_one]
    exact (show ∀ x : Rat, (1-x)*1+x=1 by intros;grind) _

theorem optional_event (hn : Nonnegative m Outcome.prob) (P : α → Bool) :
    (optional m).event (fun l => l.any P)=m.event P := by
  simp [Law.event,optional_mean hn]

theorem optional_cost (hn : Nonnegative m Outcome.prob) (f : α → Rat) :
    (optional m).mean (fun l => rs l f)=m.mean f := by
  simp [optional_mean hn]
end ConstrainedForest.PrefixLaw

import BookOrder
/-! An explicit top-down scan. Each branch sees just the links already
selected at the time it is visited. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem flat_congr {α β : Type} {xs : List α} {f g : α → List β} (h : ∀ x ∈ xs, f x = g x) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h _ List.mem_cons_self,
      ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))]

namespace Strata
variable {α : Type} {n : Nat} (step : List α → Branch n → List α)
def prior : Book n → List α → Branch n → List α
  | [],xs,_ => xs
  | q::L,xs,r => if q.top = r.top then xs else prior L (xs ++ step xs q) r

def runBook (L : Book n) (xs : List α) (q : Branch n) := step (prior step L xs q) q

variable {L : Book n} {q r : Branch n} {xs : List α}
theorem prior_head (xs : List α) (q : Branch n) (L : Book n) :
    prior step (q::L) xs q = xs := by simp [prior]
theorem prior_tail (hp : (q::L).Pairwise Earlier) (hr : r ∈ L) (xs : List α) :
    prior step (q::L) xs r = prior step L (xs ++ step xs q) r :=
  if_neg ((List.pairwise_cons.mp hp).1 r hr).1

theorem split_run (hp : (q::L).Pairwise Earlier) (xs : List α) :
    xs ++ (q::L).flatMap (runBook step (q::L) xs) =
      (xs ++ step xs q) ++ L.flatMap (runBook step L (xs ++ step xs q)) := by
  rw [List.flatMap_cons,List.append_assoc]
  have ht : runBook step (q::L) xs q = step xs q := by rw [runBook,prior_head]
  rw [ht]
  have he : ∀ r ∈ L, runBook step (q::L) xs r = runBook step L (xs ++ step xs q) r := by
    intro r hr
    rw [runBook,prior_tail step hp hr]; rfl
  rw [flat_congr he]

theorem visible {seen : Branch n → α → Prop} (hp : L.Pairwise Earlier)
    (hs : ∀ q ∈ L, ∀ r ∈ L, q=r ∨ Earlier q r →
      ∀ ys, ∀ i ∈ step ys r, ¬seen q i) (xs : List α) :
    ∀ q ∈ L, ∀ i, seen q i →
      (i ∈ prior step L xs q ↔ i ∈ xs ++ L.flatMap (runBook step L xs)) := by
  induction L generalizing xs with
  | nil => simp
  | cons r L ih =>
    intro q hq i hi
    rcases List.mem_cons.mp hq with rfl|ht
    · rw [prior_head]
      constructor
      · exact fun hm => List.mem_append.mpr (.inl hm)
      · intro hm
        rcases List.mem_append.mp hm with hh|hh
        · exact hh
        obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp hh
        have hd : q=u ∨ Earlier q u := (List.mem_cons.mp hu).elim
          (fun h => .inl h.symm) (fun h => .inr ((List.pairwise_cons.mp hp).1 _ h))
        exact False.elim (hs _ List.mem_cons_self _ hu hd (prior step (q::L) xs u) i he hi)
    · rw [prior_tail step hp ht,split_run step hp]
      exact ih (List.pairwise_cons.mp hp).2
        (fun _ ha _ hb => hs _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb)) _ q ht i hi
end Strata
end ConstrainedForest

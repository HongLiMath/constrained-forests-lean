import BundleRecovery
/-! Cardinality and cost estimates for enumerated families. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} {xs ys : List α} {f : α → Rat}
theorem nodup_of_projection {p : α → β} (h : (xs.map p).Nodup) : xs.Nodup :=
  (List.pairwise_map.mp h).imp (fun he hh => he (congrArg p hh))

theorem rs_included (hd : xs.Nodup) (hi : InSet ys xs) (hn : Nonnegative ys f) :
    rs xs f ≤ rs ys f := by
  classical
  let w := fun a b : α => ind (decide (a=b))*f b
  have ht : rs xs f ≤ rs xs (fun a => rs ys (w a)) := by
    apply rs_mono
    intro a ha
    have he := rs_ge (f:=w a)
      (fun _ hb => Rat.mul_nonneg (ind_nonneg _) (hn _ hb)) (hi _ ha)
    simpa [w] using he
  rw [rs_swap] at ht
  apply Rat.le_trans ht
  apply rs_mono
  intro b hb
  by_cases hh : b ∈ xs
  · rw [rs_single hd hh (fun a _ he => by simp [w,he])]
    simp [w,Rat.le_refl]
  · rw [rs_eq_zero (fun a ha => by
      have he : a ≠ b := by rintro rfl; contradiction
      simp [w,he])]
    exact hn b hb

theorem length_included (hd : xs.Nodup) (hi : InSet ys xs) :
    xs.length ≤ ys.length := by
  have h := rs_included (f:=fun _ => 1) hd hi (fun _ _ => (by decide +kernel : (0:Rat) ≤ 1))
  simpa only [rs_const,Rat.mul_one,Rat.natCast_le_natCast] using h

theorem length_flat_sum (xs : List α) (g : α → List β) :
    ((xs.flatMap g).length:Rat) = rs xs (fun x => ((g x).length:Rat)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,Rat.natCast_add,rs_cons,ih]

theorem length_flat_bound {c : Nat} {g : α → List β} (h : ∀ x ∈ xs, (g x).length ≤ c) :
    (xs.flatMap g).length ≤ xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi)))

theorem Law.size_bind {m : Law α} {t : α → Law β} {c : Nat} (h : ∀ i ∈ m, (t i.val).length ≤ c) :
    (m.bind t).length ≤ m.length*c := by
  apply length_flat_bound
  intro i hi
  rw [Law.times,List.length_map]
  exact h i hi
end ConstrainedForest

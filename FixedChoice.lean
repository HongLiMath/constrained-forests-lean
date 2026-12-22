import FixSources
/-! The deterministic assignment stays in support and cannot increase the given expected score. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β : Type} [DecidableEq α]
    {X Y : List α} {m e : α → Law β} {i j : α} {d : β}
    {score : (α → Law β) → Rat}

theorem AffineOn.lower (ha : AffineOn X score) (d : β) (h : ∀ j ∈ X, (m j).Valid)
    (hy : InSet X Y) :
    score (lock score d m Y) ≤ score m ∧ Narrower X m (lock score d m Y) := by
  induction Y generalizing m with
  | nil => exact ⟨Rat.le_refl,h,fun _ _ _ h' => h'⟩
  | cons i Y ih =>
    obtain ⟨h1,h2⟩ := ha.step h (hy i List.mem_cons_self) d
    obtain ⟨h3,h4⟩ := ih h2.valid (fun _ hj => hy _ (List.mem_cons_of_mem _ hj))
    exact ⟨Rat.le_trans h3 h1,h2.trans h4⟩

theorem after_lock (score : (α → Law β) → Rat) (d : β)
    (hi : i ∈ Y ∨ ∃ x, m i = pure x) : ∃ x, lock score d m Y i = pure x := by
  induction Y generalizing m with
  | nil => exact hi.resolve_left (by simp)
  | cons j Y ih =>
    apply ih (m:=stepSource score d m j)
    by_cases he : i=j
    · right
      unfold stepSource setSource
      rw [if_pos he]
      exact ⟨_,rfl⟩
    · simp only [stepSource,setSource,if_neg he]
      simpa only [List.mem_cons,he,false_or] using hi

theorem AffineOn.choose (ha : AffineOn X score) (d : β) (h : ∀ j ∈ X, (m j).Valid) :
    score (lock score d m X) ≤ score m ∧
    ∀ i ∈ X, (m i).Occurs (solution score d m X i) ∧
      lock score d m X i = pure (solution score d m X i) := by
  obtain ⟨hl,hs⟩ := ha.lower d h (Y:=X) (fun _ hx => hx)
  refine ⟨hl,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := after_lock score d (m:=m) (Or.inl hi)
  have he : solution score d m X i = x := by rw [solution,hx,pure_head]
  rw [he]
  exact ⟨hs.support i hi _ (by rw [hx,occurs_pure]),hx⟩
end ConstrainedForest.Law

import LawTools
/-! Fix one independent source at a time to a minimum conditional score. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β : Type} [DecidableEq α]
    {X Y : List α} {m e : α → Law β} {i j : α} {d : β}
    {score : (α → Law β) → Rat}

def setSource (m : α → Law β) (i : α) (x : β) (j : α) :=
  if j=i then pure x else m j

def AffineOn (X : List α) (score : (α → Law β) → Rat) :=
  ∀ m, (∀ j ∈ X, (m j).Valid) → ∀ i ∈ X, (m i).mean (fun x => score (setSource m i x)) = score m

def stepSource (score : (α → Law β) → Rat) (d : β) (m : α → Law β) (i : α) :=
  setSource m i ((m i).pickLow d (fun x => score (setSource m i x)))

def lock (score : (α → Law β) → Rat) (d : β) (m : α → Law β) (Y : List α) :=
  Y.foldl (stepSource score d) m

def solution (score : (α → Law β) → Rat) (d : β) (m : α → Law β) (Y : List α) (i : α) :=
  (lock score d m Y i).headVal d

structure Narrower (X : List α) (m e : α → Law β) : Prop where
  valid : ∀ j ∈ X, (e j).Valid
  support : ∀ j ∈ X, ∀ x, (e j).Occurs x → (m j).Occurs x

theorem narrow_step (h : ∀ j ∈ X, (m j).Valid) {x : β} (hx : (m i).Occurs x) :
    Narrower X m (setSource m i x) := by
  constructor
  · intro j hj
    rw [setSource]
    split
    · exact valid_pure _
    · exact h _ hj
  · intro j _ y hy
    rw [setSource] at hy
    split at hy
    next he =>
      subst j
      rw [← (occurs_pure _ _).mp hy]
      exact hx
    next => exact hy

omit [DecidableEq α] in
theorem Narrower.trans {t : α → Law β} (h : Narrower X m e) (k : Narrower X e t) :
    Narrower X m t :=
  ⟨k.valid,fun j hj _ hx => h.support j hj _ (k.support j hj _ hx)⟩

theorem AffineOn.step (ha : AffineOn X score) (h : ∀ j ∈ X, (m j).Valid)
    (hi : i ∈ X) (d : β) :
    score (stepSource score d m i) ≤ score m ∧ Narrower X m (stepSource score d m i) := by
  obtain ⟨ho,hp⟩ := (h i hi).pick d (fun x => score (setSource m i x))
  rw [ha m h i hi] at hp
  exact ⟨hp,narrow_step h ho⟩
end ConstrainedForest.Law

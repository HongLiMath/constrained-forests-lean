import Sweep
import Splitting
/-! Conditional expectation with history-dependent tests. Only the active charges enter the score. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α}
    {p m e : α → Law β} {d : β} {ρ : α → Nat} {s t : α → β}
    {f g : (α → Law β) → Rat}

variable [DecidableEq α]
    {P Q : α → (α → β) → (α → Law β) → Rat}


theorem sweep_bound (h : Pending X ρ p m Y) (hp : Timely X ρ p false P)
    (hq : Timely X ρ p true Q) (hf : AffineOn X f) (d : β) :
    let e := sweep P Q d Y f m
    Pending X ρ p e [] ∧ (∀ j, j ∉ Y → e j=m j) ∧
      f e + rs Y (drift P Q d p e) ≤ f m := by
  induction Y generalizing m f with
  | nil => exact ⟨h,fun _ _ => rfl,by simp [sweep]; exact Rat.le_refl⟩
  | cons i Y ih =>
    have hi := h.inside _ List.mem_cons_self
    let g := fun u => f u + P i (readOut d m) u
    have hg : AffineOn X g := hf.add (hp.affine i hi _ (h.narrows.draw d))
    let r := stepSource g d m i
    have hr : Pending X ρ p r Y := h.step hg d
    have hu : ∀ j, j ≠ i → r j=m j := fun j ne => by
      simp only [r,stepSource,setSource,if_neg ne]
    let l := fun u => g u + Q i (readOut d r) u
    have hl : AffineOn X l := hg.add (hq.affine i hi _ (hr.narrows.draw d))
    let e := sweep P Q d Y l r
    obtain ⟨he,hv,ht⟩ := ih hr hl
    refine ⟨he,?_,?_⟩
    · intro j hj
      exact (hv j (fun hj' => hj (List.mem_cons_of_mem _ hj'))).trans
        (hu j (fun hji => hj (List.mem_cons.mpr (Or.inl hji))))
    · obtain ⟨hk,hk'⟩ := schedule_known h hr he hu hv hp hq d
      have hs : g r ≤ g m := (hg.step h.narrows.valid hi d).1
      change f r + P i _ r ≤ f m + P i _ m at hs
      rw [schedule_pre h hp d,hk] at hs
      change f e + P i (readOut d m) e + Q i (readOut d r) e +
        rs Y (drift P Q d p e) ≤ f r + P i (readOut d m) r + Q i (readOut d r) r at ht
      rw [schedule_post h hq hr d,hk,hk'] at ht
      change f e + rs (i::Y) (drift P Q d p e) ≤ f m
      rw [rs_cons]
      exact drift_bound hs ht

def complete (X : List α) (ρ : α → Nat) (p : α → Law β)
    (P Q : α → (α → β) → (α → Law β) → Rat) (d : β)
    (f : (α → Law β) → Rat) := sweep P Q d (queue X ρ) f p

theorem complete_bound (hd : X.Nodup) (hv : ∀ i ∈ X, (p i).Valid)
    (hp : Timely X ρ p false P) (hq : Timely X ρ p true Q) (hf : AffineOn X f) (d : β) :
    let e := complete X ρ p P Q d f
    Draw X p (readOut d e) ∧ (∀ i ∈ X, e i=pure (readOut d e i)) ∧
    f e + rs X (drift P Q d p e) ≤ f p := by
  obtain ⟨he,_,ht⟩ := sweep_bound (initial hd hv ρ) hp hq hf d
  have hperm : (queue X ρ).Perm X := List.mergeSort_perm X _
  rw [Off.perm_rs hperm] at ht
  refine ⟨he.narrows.draw d,?_,ht⟩
  intro i hi
  obtain ⟨x,hx⟩ := he.fixed i hi (by simp)
  unfold complete readOut
  rw [hx,pure_head]

#print axioms complete_bound
end ConstrainedForest.Law

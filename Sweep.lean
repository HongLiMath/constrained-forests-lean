import Registration
/-! Each newly registered charge has zero conditional drift at its time of registration. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α}
    {p m e : α → Law β} {d : β} {ρ : α → Nat} {s t : α → β}
    {f g : (α → Law β) → Rat}

variable [DecidableEq α]
    {P Q : α → (α → β) → (α → Law β) → Rat}


def sweep (P Q : α → (α → β) → (α → Law β) → Rat) (d : β) :
    List α → ((α → Law β) → Rat) → (α → Law β) → (α → Law β)
  | [], _, m => m
  | i::Y, f, m =>
    let g := fun u => f u + P i (readOut d m) u
    let r := stepSource g d m i
    sweep P Q d Y (fun u => g u + Q i (readOut d r) u) r

def drift (P Q : α → (α → β) → (α → Law β) → Rat) (d : β)
    (p e : α → Law β) (i : α) :=
  (P i (readOut d e) e - P i (readOut d e) p) +
  (Q i (readOut d e) e - Q i (readOut d e) p)

theorem schedule_pre (h : Pending X ρ p m (i::Y)) (hp : Timely X ρ p false P)
    (d : β) :
    P i (readOut d m) m = P i (readOut d m) p := by
  apply hp.fresh i (h.inside _ List.mem_cons_self) _ (h.narrows.draw d)
  intro j hj hr
  apply h.fresh
  rcases hr with hr|⟨_,rfl⟩
  · exact h.later i List.mem_cons_self _ hj hr
  exact List.mem_cons_self

theorem schedule_post (h : Pending X ρ p m (i::Y)) (hq : Timely X ρ p true Q)
    (he : Pending X ρ p e Y) (d : β) :
    Q i (readOut d e) e = Q i (readOut d e) p := by
  apply hq.fresh i (h.inside _ List.mem_cons_self) _ (he.narrows.draw d)
  intro j hj hr
  apply he.fresh
  rcases hr with hr|⟨ht,_⟩
  · exact (List.mem_cons.mp (h.later i List.mem_cons_self _ hj hr)).resolve_left
      (fun hji => (Nat.lt_irrefl _) (hji ▸ hr))
  contradiction

theorem schedule_known (h : Pending X ρ p m (i::Y)) {r : α → Law β}
    (hr : Pending X ρ p r Y) (he : Pending X ρ p e [])
    (hu : ∀ j, j ≠ i → r j=m j) (hv : ∀ j, j ∉ Y → e j=r j)
    (hp : Timely X ρ p false P) (hq : Timely X ρ p true Q) (d : β) :
    P i (readOut d m) = P i (readOut d e) ∧ Q i (readOut d r) = Q i (readOut d e) := by
  have hi := h.inside _ List.mem_cons_self
  have ht : ∀ j, ρ j < ρ i → j ∉ Y :=
    fun j hj h' => Nat.not_le.mpr hj ((List.pairwise_cons.mp h.ordered).1 j h')
  constructor
  · apply hp.known i hi _ _ (h.narrows.draw d) (he.narrows.draw d)
    intro j _ hj
    rcases hj with hj|⟨hz,_⟩
    · have ne : j ≠ i := by rintro rfl; exact (Nat.lt_irrefl _) hj
      rw [readOut,readOut,hv _ (ht j hj),hu _ ne]
    contradiction
  · apply hq.known i hi _ _ (hr.narrows.draw d) (he.narrows.draw d)
    intro j _ hj
    have hy : j ∉ Y := hj.elim (ht j) (fun ⟨_,he⟩ => he.symm ▸ (List.nodup_cons.mp h.simple).1)
    rw [readOut,readOut,hv _ hy]

omit [DecidableEq α] in
theorem drift_bound {a b c r u v w x y : Rat}
    (hs : b+u ≤ a+v) (ht : c+w+x+r ≤ b+u+y) :
    c+((w-v)+(x-y)+r) ≤ a := by grind
end ConstrainedForest.Law

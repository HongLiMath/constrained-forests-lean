import OuterLanding
/-! Two independent finite draws and bounds by additive majorants. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {m : Law α} {r : Law β} {h : α → β → γ}
    {z : γ} {f : α → Rat} {g : β → Rat} {p : γ → Rat}
def combine (m : Law α) (r : Law β) (h : α → β → γ) := m.bind (fun x => r.push (h x))

theorem combine_valid (hm : m.Valid) (hr : r.Valid) (h : α → β → γ) :
    (m.combine r h).Valid :=
  hm.bind fun _ _ => hr.push _

theorem combine_cases (hz : (m.combine r h).Occurs z) :
    ∃ x, m.Occurs x ∧ ∃ y, r.Occurs y ∧ z=h x y := by
  obtain ⟨i,hi,rfl⟩ := hz
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  exact ⟨_,⟨a,ha,rfl⟩,_,⟨c,hc,rfl⟩,rfl⟩

theorem combine_bound (hm : m.Valid) (hr : r.Valid)
    (he : ∀ x, m.Occurs x → ∀ y, r.Occurs y → p (h x y) ≤ f x+g y) :
    (m.combine r h).mean p ≤ m.mean f + r.mean g := by
  rw [combine,mean_bind]
  have hb : m.mean f + r.mean g=m.mean (fun x => f x + r.mean g) := by
    rw [mean_add,hm.constant]
  rw [hb]
  apply hm.mono
  intro i hi
  rw [mean_push]
  have hc : f i.val+r.mean g=r.mean (fun y => f i.val+g y) := by
    rw [mean_add,hr.constant]
  rw [hc]
  exact hr.mono fun a ha => he _ ⟨_,hi,rfl⟩ _ ⟨_,ha,rfl⟩

theorem combine_event (hm : m.Valid) (hr : r.Valid)
    {P : γ → Bool} {F : α → Bool} {G : β → Bool}
    (he : ∀ x, m.Occurs x → ∀ y, r.Occurs y →
      P (h x y)=true → F x=true ∨ G y=true) :
    (m.combine r h).event P ≤ m.event F + r.event G := by
  apply combine_bound hm hr
  intro x hx y hy
  have hh := he x hx y hy
  change ind (P (h x y)) ≤ ind (F x)+ind (G y)
  cases ha : F x <;> cases hb : G y <;> cases hc : P (h x y) <;>
    first | decide +kernel | grind
end ConstrainedForest.Law

import WholeTrial
/-! Elementary operations on finite probability spaces and a minimum-expectation choice. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {m : Law α} {v : Law β} {f g : α → Rat}

def Occurs (m : Law α) (x : α) := ∃ i ∈ m, i.val=x
def headVal (m : Law α) (x : α) := (m.headD ⟨0,x⟩).val

@[simp] theorem pure_head (x y : α) : (pure x).headVal y = x := rfl
@[simp] theorem occurs_pure (x y : α) : (pure x).Occurs y ↔ x=y := by
  simp [Occurs,pure]

theorem mean_on (h : ∀ x, m.Occurs x → f x=g x) : m.mean f=m.mean g := by
  apply rs_congr
  intro i hi
  rw [h i.val ⟨i,hi,rfl⟩]

theorem swap (m : Law α) (v : Law β) (h : α → β → Rat) :
    m.mean (fun x => v.mean (h x)) = v.mean (fun y => m.mean (fun x => h x y)) := by
  unfold mean
  simp only [← rs_smul]
  rw [rs_swap m v (fun i j => i.prob*(j.prob*h i.val j.val))]
  apply rs_congr
  intro j _
  apply rs_congr
  intro i _
  grind

def pickLow (m : Law α) (x : α) (f : α → Rat) :=
  ((argmin (fun i => f i.val) m).getD ⟨0,x⟩).val

theorem Valid.pick (h : m.Valid) (x : α) (f : α → Rat) :
    m.Occurs (m.pickLow x f) ∧ f (m.pickLow x f) ≤ m.mean f := by
  obtain ⟨i,hi⟩ := argmin_exists (w:=fun i : Outcome α => f i.val) h.exists_outcome
  obtain ⟨hm,hl⟩ := argmin_spec hi
  simp only [pickLow,hi,Option.getD_some]
  exact ⟨⟨i,hm,rfl⟩,h.lower hl⟩
end ConstrainedForest.Law

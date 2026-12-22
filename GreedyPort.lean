import DoubleRequest
/-! One pass through the available stars. Each step spends the smallest remaining endpoint balance. -/
set_option autoImplicit false
namespace ConstrainedForest.GreedyPort
open Law
variable {α β : Type} [DecidableEq α] {F : β → List α} {w : α → Rat} {L : List β}
    {X : List α} {x : α} {z : β} {k : Rat} {i : Outcome β}

def uses (F : β → List α) (x : α) (z : β) := ind (decide (x ∈ F z))
def offer (F : β → List α) (w : α → Rat) (z : β) := ((argmin w (F z)).map w).getD 0
def after (F : β → List α) (w : α → Rat) (z : β) (x : α) :=
  w x - offer F w z * uses F x z
def issue (F : β → List α) (w : α → Rat) : List β → Law β
  | [] => []
  | z::zs => ⟨offer F w z,z⟩ :: issue F (after F w z) zs
def balance (F : β → List α) (w : α → Rat) (L : List β) (x : α) :=
  w x - (issue F w L).mean (uses F x)
def draw (F : β → List α) (w : α → Rat) (L : List β) :=
  (Law.proportional (issue F w L) Outcome.prob).push Outcome.val

omit [DecidableEq α] in
theorem offer_spec (hz : ∃ x, x ∈ F z) :
    (∃ x ∈ F z, offer F w z=w x) ∧ ∀ x ∈ F z, offer F w z≤w x := by
  obtain ⟨x,hx⟩ := argmin_exists (w:=w) hz
  obtain ⟨hu,he⟩ := argmin_spec hx
  simp only [offer,hx,Option.map_some,Option.getD_some]
  exact ⟨⟨_,hu,rfl⟩,he⟩

theorem after_nn (hw : ∀ x, 0≤w x) (z : β) : ∀ x, 0≤after F w z x := by
  intro x
  by_cases hx : x ∈ F z
  · simp only [after,uses,decide_eq_true hx,ind_true,Rat.mul_one]
    exact (show ∀ a b : Rat, b≤a → 0≤a-b by intros;grind) _ _ ((offer_spec ⟨_,hx⟩).2 x hx)
  simp only [after,uses,decide_eq_false hx,ind_false,Rat.mul_zero]
  exact (show ∀ a : Rat, 0≤a → 0≤a-0 by intros;grind) _ (hw x)

theorem balance_cons (x : α) : balance F w (z::L) x=balance F (after F w z) L x := by
  simp only [balance,issue,mean,rs_cons,after]
  exact (show ∀ a b c : Rat, a-(b+c)=a-b-c by intros;grind) _ _ _

theorem issued (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y) :
    Nonnegative (issue F w L) Outcome.prob ∧ ∀ i ∈ issue F w L, i.val ∈ L := by
  induction L generalizing w with
  | nil => simp [issue,Nonnegative]
  | cons z zs ih =>
    obtain ⟨hx,hy⟩ := ih (after_nn hw z) (fun y he => hl y (List.mem_cons_of_mem _ he))
    obtain ⟨x,_,he⟩ := (offer_spec (w:=w) (hl z List.mem_cons_self)).1
    rw [issue]
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact he.symm ▸ hw x
      exact hx _ hi
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (hy _ hi)
end ConstrainedForest.GreedyPort

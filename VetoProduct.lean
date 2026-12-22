import FixedChoice
/-! The probability that all other sources permit a given deletion. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β : Type} [DecidableEq α]
    {X Y : List α} {m e : α → Law β} {i j : α} {d : β}
    {score : (α → Law β) → Rat}

def mult {γ : Type} : List γ → (γ → Rat) → Rat
  | [], _ => 1
  | a::S, f => f a * mult S f

omit [DecidableEq α] in
theorem mult_congr {f g : α → Rat} (h : ∀ a ∈ X, f a = g a) : mult X f=mult X g := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [mult,mult,h _ List.mem_cons_self,ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))]

omit [DecidableEq α] in
theorem mult_ind (X : List α) (p : α → Bool) :
    mult X (fun a => ind (p a)) = ind (X.all p) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [mult,ih,List.all_cons]
    cases p a <;> simp

def permits (X : List α) (i : α) (p : α → β → Bool) (m : α → Law β) :=
  mult X fun j => if j=i then 1 else (m j).event (p j)

theorem permit_other {k : α} (p : α → β → Bool) (x : β)
    (h : i=k ∨ i ∉ X) : permits X k p (setSource m i x) = permits X k p m := by
  apply mult_congr
  intro j hj
  by_cases he : j=i
  · subst j
    have hi := h.resolve_right (fun hn => hn hj)
    simp [hi]
  · simp [setSource,he]

theorem permit_mean (hd : X.Nodup) (hv : (m i).Valid) (k : α) (p : α → β → Bool) :
    (m i).mean (fun x => permits X k p (setSource m i x)) = permits X k p m := by
  induction X with
  | nil => exact hv.constant _
  | cons j X ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    by_cases he : j=i
    · subst j
      have hg := fun x : β => permit_other (m:=m) (k:=k) p x (Or.inr hn)
      have hh : ∀ u : α → Law β, permits (i::X) k p u =
          (if i=k then 1 else (u i).event (p i))*permits X k p u := fun _ => rfl
      by_cases hh' : i=k
      · simp only [hh,hg,if_pos hh',hv.constant]
      · simp only [hh,hg,if_neg hh',mean_mul]
        simp [setSource,event]
    · have hh : ∀ u : α → Law β, permits (j::X) k p u =
          (if j=k then 1 else (u j).event (p j))*permits X k p u := fun _ => rfl
      have hg : ∀ x, setSource m i x j = m j := fun _ => if_neg he
      simp only [hh,hg,mean_smul,ih ht]
end ConstrainedForest.Law

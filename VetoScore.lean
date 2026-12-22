import VetoProduct
/-! A local saving is allowed exactly when every other chosen label permits it. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β : Type} [DecidableEq α]
    {X Y : List α} {m e : α → Law β} {i j : α} {d : β}
    {score : (α → Law β) → Rat}

structure Payoff (α β : Type) where
  cost : α → β → Rat
  gain : α → β → Rat
  allows : α → β → α → β → Bool

namespace Payoff
variable (p : Payoff α β)

def term (X : List α) (m : α → Law β) (i : α) :=
  (m i).mean fun x => p.cost i x - p.gain i x * permits X i (p.allows i x) m

def objective (X : List α) (m : α → Law β) := rs X (p.term X m)

def ok (X : List α) (s : α → β) (i : α) :=
  X.all fun j => if j=i then true else p.allows i (s i) j (s j)

def actual (X : List α) (s : α → β) (i : α) :=
  p.cost i (s i) - p.gain i (s i) * ind (p.ok X s i)

theorem term_affine (hd : X.Nodup) (hv : (m i).Valid) (j : α) :
    (m i).mean (fun x => p.term X (setSource m i x) j) = p.term X m j := by
  by_cases he : j=i
  · subst j
    have hf : ∀ x, setSource m i x i = pure x := fun _ => if_pos rfl
    unfold term
    apply mean_on
    intro x _
    rw [hf,mean_pure,permit_other _ _ (Or.inl rfl)]
  · have hf : ∀ x, setSource m i x j = m j := fun _ => if_neg he
    unfold term
    simp only [hf]
    rw [swap]
    apply mean_on
    intro y _
    rw [mean_sub,hv.constant,mean_smul,permit_mean hd hv]

theorem affine (hd : X.Nodup) : AffineOn X (p.objective X) := by
  intro m hm i hi
  unfold objective
  rw [mean_sum _ _ (fun x => p.term X (setSource m i x))]
  exact rs_congr (fun j _ => p.term_affine hd (hm _ hi) j)
end Payoff
end ConstrainedForest.Law

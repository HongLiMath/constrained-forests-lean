import MissAffine
/-! Fix the outcomes to preserve expected ticket cost minus the price of distinct hits. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α} {P : α → β → Bool}
    {m : α → Law β} {w : α → Rat} {U : List γ} {z : Rat}


structure HitPlan (α β γ : Type) where
  slots : List α
  goals : List γ
  fee : β → Rat
  price : γ → Rat
  hit : γ → α → β → Bool

namespace HitPlan
variable (A : HitPlan α β γ)
def score (m : α → Law β) :=
  rs A.slots (fun i => (m i).mean A.fee) -
  rs A.goals (fun q => (1-miss A.slots (A.hit q) m)*A.price q)
def reached (s : α → β) (q : γ) := A.slots.any (fun i => A.hit q i (s i))
def earned (s : α → β) := A.goals.filter (A.reached s)

theorem fixed {s : α → β} (h : ∀ i ∈ A.slots, m i=pure (s i)) :
    A.score m = rs A.slots (fun i => A.fee (s i)) - rs (A.earned s) A.price := by
  rw [score,earned,rs_filter]
  congr 1
  · exact rs_congr fun i hi => by rw [h _ hi,mean_pure]
  exact rs_congr fun q _ => by rw [miss_fixed h];rfl

variable [DecidableEq α]
def choose (m : α → Law β) (d : β) := solution A.score d m A.slots
theorem affine (hd : A.slots.Nodup) : AffineOn A.slots A.score := by
  intro m hm i hi
  rw [show (fun x => A.score (setSource m i x)) =
    fun x => rs A.slots (fun j => (setSource m i x j).mean A.fee) -
      rs A.goals (fun q => (1-miss A.slots (A.hit q) (setSource m i x))*A.price q) from rfl]
  rw [mean_sub,mean_sum,mean_sum,score]
  congr 1
  · exact rs_congr fun j _ => mean_set (hm _ hi) _ _
  apply rs_congr
  intro q _
  rw [mean_mul,mean_sub,(hm _ hi).constant,miss_mean hd hi]

theorem choose_spec (hd : A.slots.Nodup) (hv : ∀ i ∈ A.slots, (m i).Valid) (d : β) :
    (∀ i ∈ A.slots, (m i).Occurs (A.choose m d i)) ∧
    rs A.slots (fun i => A.fee (A.choose m d i)) - rs (A.earned (A.choose m d)) A.price ≤ A.score m := by
  obtain ⟨hu,hs⟩ := (A.affine hd).choose d hv
  rw [A.fixed (s:=A.choose m d) (fun i hi => (hs _ hi).2)] at hu
  exact ⟨fun _ hi => (hs _ hi).1,hu⟩
#print axioms choose_spec
end HitPlan
end ConstrainedForest.Law

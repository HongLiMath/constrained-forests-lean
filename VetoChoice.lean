import VetoScore
/-! Conditional expectations produce a concrete label at every merger. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β : Type} [DecidableEq α]
    {X Y : List α} {m e : α → Law β} {i j : α} {d : β}
    {score : (α → Law β) → Rat}

namespace Payoff
variable (p : Payoff α β) {s : α → β}

def choose (X : List α) (m : α → Law β) (d : β) := solution (p.objective X) d m X

theorem fixed (h : ∀ j ∈ X, m j = pure (s j)) (hi : i ∈ X) :
    p.term X m i = p.actual X s i := by
  rw [term,h i hi,mean_pure,actual,ok,← mult_ind]
  have he : permits X i (p.allows i (s i)) m =
      mult X (fun j => ind (if j=i then true else p.allows i (s i) j (s j))) := by
    apply mult_congr
    intro j hj
    rw [h _ hj]
    split
    · rfl
    · exact mean_pure _ _
  rw [he]

theorem choice (hd : X.Nodup) (hv : ∀ j ∈ X, (m j).Valid) (d : β) :
    (∀ i ∈ X, (m i).Occurs (p.choose X m d i)) ∧
    rs X (p.actual X (p.choose X m d)) ≤ p.objective X m := by
  obtain ⟨he,hs⟩ := (p.affine hd).choose d hv
  refine ⟨fun i hi => (hs i hi).1,?_⟩
  have hh : p.objective X (lock (p.objective X) d m X) = rs X (p.actual X (p.choose X m d)) :=
    rs_congr fun _ hi => p.fixed (fun j hj => (hs _ hj).2) hi
  rw [← hh]
  exact he
end Payoff
end ConstrainedForest.Law

#print axioms ConstrainedForest.Law.Payoff.choice

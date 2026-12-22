import DiffuseAvoidance
/-! The same conditional-expectation algorithm also handles rewards for avoiding all hits. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open Kruskal
variable {α β : Type} {X Y : List α} {w : α → Rat} {c : Rat} {m : α → Law β}


variable {γ : Type} [DecidableEq α]
theorem choose_avoid (hd : X.Nodup) (hv : ∀ i ∈ X, (m i).Valid)
    (Y : List γ) (f : β → Rat) (p : γ → Rat) (P : γ → α → β → Bool) (d : β) :
    let A : HitPlan α β γ := ⟨X,Y,fun b => 2*f b,fun q => -p q,P⟩
    let s := A.choose m d
    2*rs X (fun i => f (s i)) - rs (Y.filter fun q => !A.reached s q) p ≤
    2*rs X (fun i => (m i).mean f) - rs Y (fun q => miss X (P q) m*p q) := by
  intro A s
  have h1 : rs (A.earned s) A.price = rs (Y.filter fun q => !A.reached s q) p - rs Y p := by
    rw [HitPlan.earned,rs_filter,rs_filter,←rs_sub]
    apply rs_congr
    intro q _
    change ind (A.reached s q)*(-p q)=ind (!A.reached s q)*p q-p q
    cases A.reached s q <;> simp <;> grind
  have h2 : rs Y (fun q => (1-miss X (P q) m)*(-p q)) =
      rs Y (fun q => miss X (P q) m*p q) - rs Y p := by
    rw [←rs_sub]
    exact rs_congr fun _ _ => (show ∀ x y : Rat, (1-x)*(-y)=x*y-y by intros;grind) _ _
  have hh := (A.choose_spec hd hv d).2
  change rs X (fun i => 2*f (s i)) - rs (A.earned s) A.price ≤
    rs X (fun i => (m i).mean (fun b => 2*f b)) - rs Y (fun q => (1-miss X (P q) m)*(-p q)) at hh
  rw [h1,h2] at hh
  simp only [mean_smul,rs_smul] at hh
  exact (show ∀ x y a b c : Rat, x-(a-c) ≤ y-(b-c) → x-a ≤ y-b by intros;grind)
    _ _ _ _ _ hh
end ConstrainedForest.Law

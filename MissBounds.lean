import ProductLower
/-! Avoidance bounds for independent sources. A source's outcome may itself be a dependent list. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open Kruskal
variable {α β : Type} {X Y : List α} {w : α → Rat} {c : Rat} {m : α → Law β}


variable {P : α → β → Bool}
theorem miss_product (hv : ∀ i ∈ X, (m i).Valid) (P : α → β → Bool) :
    miss X P m = mult X (fun i => 1-(m i).event (P i)) :=
  mult_congr fun i hi => (hv i hi).complement _

theorem miss_lower (hv : ∀ i ∈ X, (m i).Valid) (P : α → β → Bool) :
    1-rs X (fun i => (m i).event (P i)) ≤ miss X P m := by
  rw [miss_product hv P]
  exact union_avoid (fun _ hi => (hv _ hi).lower (fun _ _ => ind_nonneg _))
    (fun _ hi => (hv _ hi).upper (fun _ _ => ind_le _))

theorem dispersed (hv : ∀ i ∈ X, (m i).Valid)
    (hu : ∀ i ∈ X, (m i).event (P i) ≤ 1-c)
    (hc : 0 ≤ c) (hs : c ≤ 1) (ht : 10*rs X (fun i => (m i).event (P i)) ≤ 11) :
    c ≤ 5*miss X P m := by
  rw [miss_product hv P]
  exact spread_lower (fun _ hi => (hv _ hi).lower (fun _ _ => ind_nonneg _)) hu hc hs ht
end ConstrainedForest.Law

import PortBalances
/-! Normalized draws after a successful packing satisfy every endpoint-event bound. -/
set_option autoImplicit false
namespace ConstrainedForest.GreedyPort
open Law
variable {α β : Type} [DecidableEq α] {F : β → List α} {w : α → Rat} {L : List β}
    {X : List α} {x : α} {z : β} {k : Rat} {i : Outcome β}

theorem valid (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y)
    (ht : 0<(issue F w L).total) : (draw F w L).Valid :=
  (proportional_valid (issued hw hl).1 ht).push _

theorem supported (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y)
    (hz : (draw F w L).Occurs z) : z ∈ L := by
  obtain ⟨i,hi,rfl⟩ := hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  exact (issued hw hl).2 u.val (proportional_mem.mp hu).1

theorem event (hw : ∀ x, 0≤w x) (hl : ∀ y ∈ L, ∃ x, x ∈ F y) (hk : 0<k)
    (ht : k≤(issue F w L).total) (p : β → Bool)
    (hp : ∀ y ∈ L, p y=true → ∃ x ∈ X, x ∈ F y) :
    k*(draw F w L).event p ≤ rs X w := by
  have hn := issued hw hl
  have hh := lt_le hk ht
  have hu := (valid hw hl hh).lower (f:=fun y => ind (p y)) (fun _ _ => ind_nonneg _)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ht hu)
  rw [draw,mean_push,Law.total,proportional_scaled hn.1 hh]
  apply Rat.le_trans _ (rs_mono (xs:=X) (fun x _ => spent hw hl x))
  simp only [mean]
  rw [rs_swap]
  apply rs_mono
  intro i hi
  rw [rs_smul]
  apply Rat.mul_le_mul_of_nonneg_left _ (hn.1 _ hi)
  have hu : Nonnegative X (fun x => uses F x i.val) := fun _ _ => ind_nonneg _
  cases he : p i.val with
  | false => exact rs_nonneg hu
  | true =>
    obtain ⟨x,hx,he⟩ := hp _ (hn.2 _ hi) he
    simpa only [uses,decide_eq_true he,ind_true] using rs_ge hu hx
#print axioms event
end ConstrainedForest.GreedyPort

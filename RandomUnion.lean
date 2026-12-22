import TrialBound
/-! An auxiliary law for analysis only. The algorithm evaluates its marginals and products without expanding it. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {m : Law α} {v : Law β} {f g : α → Rat}

def gather (m : α → Law (List β)) : List α → Law (List β)
  | [] => pure []
  | a::X => (m a).bind fun U => (gather m X).push fun V => U++V

variable {X : List α} {b : α → Law (List β)}

theorem gather_valid (hv : ∀ i ∈ X, (b i).Valid) : (gather b X).Valid := by
  induction X with
  | nil => exact valid_pure _
  | cons i X ih =>
    rw [gather]
    exact (hv _ List.mem_cons_self).bind fun _ _ =>
      (ih (fun _ hi => hv _ (List.mem_cons_of_mem _ hi))).push _

theorem gather_spend (hv : ∀ i ∈ X, (b i).Valid) (w : β → Rat) :
    (gather b X).mean (fun V => rs V w) = rs X (fun i => (b i).mean (fun U => rs U w)) := by
  induction X with
  | nil => simp [gather]
  | cons i X ih =>
    have ht : ∀ j ∈ X, (b j).Valid := fun j hj => hv j (List.mem_cons_of_mem i hj)
    rw [gather,mean_bind,rs_cons]
    simp only [mean_push,rs_append,mean_add,(gather_valid ht).constant,
      (hv _ List.mem_cons_self).constant,ih ht]

theorem gather_event (b : α → Law (List β)) (X : List α)
    {p : List β → Bool} (h0 : p [] = true) (h : ∀ U V, p (U++V) = (p U && p V)) :
    (gather b X).event p = mult X (fun i => (b i).event p) := by
  induction X with
  | nil => simp [gather,event,h0,mult]
  | cons i X ih =>
    have hh : ∀ U V, ind (p (U++V)) = ind (p U)*ind (p V) := by
      intro U V
      rw [h]
      cases p U <;> simp
    rw [mult,← ih]
    simp only [gather,event,mean_bind,mean_push,hh,mean_smul,mean_mul]
end ConstrainedForest.Law

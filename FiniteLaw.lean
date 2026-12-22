import TreeMinimum
/-! Finite rational distributions, retaining duplicate outcomes and
their labels. Zero weights can be removed by filtering. -/
set_option autoImplicit false
namespace ConstrainedForest

structure Outcome (α : Type) where
  prob : Rat
  val : α
  deriving DecidableEq

abbrev Law (α : Type) := List (Outcome α)
namespace Law
variable {α β δ : Type}
def mean (m : Law α) (f : α → Rat) := rs m (fun i => i.prob*f i.val)
def total (m : Law α) := rs m Outcome.prob
structure Valid (m : Law α) : Prop where
  pos : ∀ i ∈ m, 0 < i.prob
  unit : m.total = 1
def Supports (m : Law α) (R : α → Prop) := ∀ i ∈ m, R i.val
def pure (a : α) : Law α := [⟨1,a⟩]
def push (m : Law α) (f : α → β) : Law β := m.map fun i => ⟨i.prob,f i.val⟩
def times (a : Rat) (m : Law α) : Law α := m.map fun i => ⟨a*i.prob,i.val⟩
def bind (m : Law α) (f : α → Law β) : Law β :=
  m.flatMap fun i => (f i.val).times i.prob
def event (m : Law α) (p : α → Bool) := m.mean (fun a => ind (p a))

variable {m : Law α} {f g : α → Rat}
theorem mean_add (m : Law α) (f g : α → Rat) :
    m.mean (fun a => f a + g a) = m.mean f + m.mean g := by
  simp only [mean,Rat.mul_add,rs_add]
theorem mean_sub (m : Law α) (f g : α → Rat) :
    m.mean (fun a => f a - g a) = m.mean f - m.mean g := by
  unfold mean
  rw [← rs_sub]
  exact rs_congr fun _ _ => by grind

theorem mean_mul (m : Law α) (f : α → Rat) (c : Rat) :
    m.mean (fun a => f a*c) = m.mean f*c := by
  simp only [mean,← Rat.mul_assoc,rs_mul]
theorem mean_smul (m : Law α) (c : Rat) (f : α → Rat) :
    m.mean (fun a => c*f a) = c*m.mean f := by
  unfold mean
  rw [← rs_smul]; exact rs_congr fun _ _ => by grind
theorem mean_sum (m : Law α) (xs : List β) (f : α → β → Rat) :
    m.mean (fun a => rs xs (f a)) = rs xs (fun b => m.mean (fun a => f a b)) := by
  unfold mean
  rw [rs_swap xs]
  exact rs_congr fun _ _ => (rs_smul _ _ _).symm

@[simp] theorem mean_pure (a : α) (f : α → Rat) : (pure a).mean f = f a := by simp [pure,mean]
@[simp] theorem mean_push (m : Law α) (t : α → β) (f : β → Rat) :
    (m.push t).mean f = m.mean (fun a => f (t a)) := rs_map _ _ _
theorem mean_times (m : Law α) (c : Rat) (f : α → Rat) :
    (m.times c).mean f = c*m.mean f := by
  unfold mean times
  rw [rs_map,← rs_smul]; exact rs_congr fun _ _ => Rat.mul_assoc _ _ _
theorem mean_bind (m : Law α) (t : α → Law β) (g : β → Rat) :
    (m.bind t).mean g = m.mean (fun a => (t a).mean g) := by
  unfold bind
  rw [mean,rs_flat]
  exact rs_congr fun _ _ => mean_times _ _ _
theorem mean_one (m : Law α) : m.mean (fun _ => 1) = m.total := by simp [mean,total]
theorem mean_const (m : Law α) (r : Rat) : m.mean (fun _ => r) = m.total*r :=
  rs_mul _ _ _
theorem total_times (m : Law α) (c : Rat) : (m.times c).total = c*m.total := by
  rw [← mean_one,mean_times,mean_one]

theorem valid_pure (a : α) : (pure a).Valid := by
  constructor
  · intro i hi
    rw [pure,List.mem_singleton] at hi
    subst i; exact (by decide +kernel : (0:Rat)<1)
  · simp [pure,total]

namespace Valid
variable (h : m.Valid)
include h
theorem nonneg {i : Outcome α} (hi : i ∈ m) : 0 ≤ i.prob := Rat.le_of_lt (h.pos i hi)
theorem mono (he : ∀ i ∈ m, f i.val ≤ g i.val) : m.mean f ≤ m.mean g :=
  rs_mono fun _ hi => Rat.mul_le_mul_of_nonneg_left (he _ hi) (h.nonneg hi)
theorem constant (r : Rat) : m.mean (fun _ => r) = r := by rw [mean_const,h.unit,Rat.one_mul]
theorem lower {r : Rat} (hl : ∀ i ∈ m, r ≤ f i.val) : r ≤ m.mean f :=
  (h.constant r) ▸ h.mono (f:=fun _ => r) hl
theorem upper {r : Rat} (hu : ∀ i ∈ m, f i.val ≤ r) : m.mean f ≤ r :=
  (h.constant r) ▸ h.mono (g:=fun _ => r) hu
theorem exists_outcome : ∃ i, i ∈ m := by
  apply List.exists_mem_of_ne_nil
  intro hh
  have he := h.unit
  rw [hh,total,rs_nil] at he
  exact (by decide +kernel : (0:Rat) ≠ 1) he
theorem push (t : α → β) : (m.push t).Valid := by
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact h.pos _ hj
  · rw [← mean_one,mean_push,mean_one,h.unit]

theorem bind {t : α → Law β} (ht : ∀ i ∈ m, (t i.val).Valid) : (m.bind t).Valid := by
  constructor
  · intro i hi
    obtain ⟨j,hj,hi'⟩ := List.mem_flatMap.mp hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi'
    exact Rat.mul_pos (h.pos _ hj) ((ht _ hj).pos _ hk)
  · rw [← mean_one,mean_bind]
    refine Eq.trans ?_ (h.constant 1)
    apply rs_congr
    intro i hi
    exact congrArg (i.prob*·) ((ht i hi).constant 1)
end Valid
end Law
end ConstrainedForest

import TreeVectors
import MeshSize
/-! A step-function model of a finitely supported rational law.
Endpoints are assigned to the interval on the right. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α : Type}

def marks (a : Rat) : Law α → List Rat
  | [] => []
  | i::m => (a+i.prob) :: marks (a+i.prob) m

def draw (z : α) (u a : Rat) : Law α → α
  | [] => z
  | i::m => if u < a+i.prob then i.val else draw z u (a+i.prob) m

def step (f : α → Rat) (a : Rat) : Law α → Rat → Rat
  | [] => fun _ => 0
  | i::m => fun u => (below (a+i.prob) u - below a u)*f i.val + step f (a+i.prob) m u

def Positive (m : Law α) := ∀ i ∈ m, 0 < i.prob

theorem marks_size (a : Rat) (m : Law α) : (marks a m).length = m.length := by
  induction m generalizing a with
  | nil => rfl
  | cons i m ih => simp [marks,ih]

variable {a u : Rat} {m : Law α} {i : Outcome α}

theorem total_cons : total (i::m) = i.prob + m.total := rfl
theorem Positive.tail (h : Positive (i::m)) : Positive m :=
  fun _ hi => h _ (List.mem_cons_of_mem _ hi)
theorem Positive.head (h : Positive (i::m)) : 0 < i.prob := h _ List.mem_cons_self
theorem Positive.nonneg (h : Positive m) : 0 ≤ m.total :=
  rs_nonneg (fun _ hi => Rat.le_of_lt (h _ hi))

theorem step_before (h : Positive m) (hu : u < a) (f : α → Rat) : step f a m u = 0 := by
  induction m generalizing a with
  | nil => rfl
  | cons i m ih =>
    have he := h.head
    have ht : u < a+i.prob := by grind
    simp only [step,ih h.tail ht]
    simp [below,ht,hu]; grind

theorem draw_member (h : Positive m) (ha : a ≤ u) (hb : u < a + m.total) (z : α) :
    ∃ i ∈ m, draw z u a m = i.val ∧ ∀ f, step f a m u = f i.val := by
  induction m generalizing a with
  | nil =>
    have : total ([] : Law α) = 0 := rfl
    grind
  | cons i m ih =>
    rw [draw]
    by_cases ht : u < a+i.prob
    · refine ⟨i,List.mem_cons_self,if_pos ht,?_⟩
      intro f
      simp only [step,step_before h.tail ht]
      simp [below,ht,Rat.not_lt.mpr ha]; grind
    · rw [total_cons] at hb
      have hc : a+i.prob ≤ u := Rat.not_lt.mp ht
      obtain ⟨j,hj,hj',hf⟩ := ih h.tail hc (by grind)
      refine ⟨j,List.mem_cons_of_mem _ hj,by rw [if_neg ht,hj'],?_⟩
      intro f
      simp only [step,hf]
      simp [below,ht,Rat.not_lt.mpr ha]; grind

theorem integrate_step {ds : Mesh} {xs : List Rat} (hd : Part 0 1 xs ds) (h : Positive m)
    (ha : 0 ≤ a) (hb : a + m.total ≤ 1) (he : area ds (below a) = a)
    (hc : InSet xs (marks a m)) (f : α → Rat) :
    area ds (step f a m) = m.mean f := by
  induction m generalizing a with
  | nil => simp [step,area_const,mean]
  | cons i m ih =>
    rw [total_cons] at hb
    have h1 := h.head
    have h2 := h.tail.nonneg
    have ht : 0 ≤ a+i.prob := by grind
    have h3 := hd.below_eq (a+i.prob) (hc _ (by rw [marks]; exact List.mem_cons_self)) ht
      (by grind)
    rw [show ∀ x : Rat, x-0=x by intros; grind] at h3
    have h4 := ih h.tail ht (by grind) h3 (fun x hx => hc x (by
      rw [marks]; exact List.mem_cons_of_mem _ hx))
    rw [step,area_add,area_mul,area_sub,h4,h3,he]
    change _ = i.prob * f i.val + mean m f
    grind
end ConstrainedForest.Law

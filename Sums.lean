import Proper
/-! Finite rational sums for cut rows and event histories. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type}
attribute [simp] Rat.zero_add Rat.add_zero

def rs (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum
def ind (b : Bool) : Rat := if b then 1 else 0

@[simp] theorem ind_false : ind false = 0 := rfl
@[simp] theorem ind_true : ind true = 1 := rfl
theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp <;> grind
theorem ind_le (b : Bool) : ind b ≤ 1 := by cases b <;> simp <;> grind
theorem ind_mono {a b : Bool} (h : a = true → b = true) : ind a ≤ ind b := by
  cases x : a <;> cases y : b <;> simp <;> grind

@[simp] theorem rs_nil (f : α → Rat) : rs [] f = 0 := rfl
@[simp] theorem rs_cons (x : α) (xs : List α) (f : α → Rat) :
    rs (x::xs) f = f x + rs xs f := rfl

theorem rs_congr {xs : List α} {f g : α → Rat} (h : ∀ x ∈ xs, f x = g x) :
    rs xs f = rs xs g := by unfold rs; rw [List.map_congr_left h]

theorem rs_mono {xs : List α} {f g : α → Rat} (h : ∀ x ∈ xs, f x ≤ g x) :
    rs xs f ≤ rs xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have ha := h a (by simp)
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [rs_cons,rs_cons]
    grind

@[simp] theorem rs_zero (xs : List α) : rs xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem rs_eq_zero {xs : List α} {f : α → Rat} (h : ∀ x ∈ xs, f x = 0) :
    rs xs f = 0 := (rs_congr (g:=fun _ => 0) h).trans (rs_zero _)

theorem rs_nonneg {xs : List α} {f : α → Rat} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ rs xs f := by
  have hh := rs_mono (xs:=xs) (f:=fun _ => 0) (g:=f) h
  rwa [rs_zero] at hh

theorem rs_ge {xs : List α} {f : α → Rat} (h : ∀ x ∈ xs, 0 ≤ f x)
    {x : α} (hx : x ∈ xs) : f x ≤ rs xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have ha := h a (by simp)
    have hh : ∀ x ∈ xs, 0 ≤ f x := fun x h' => h x (List.mem_cons_of_mem _ h')
    rw [rs_cons]
    rcases List.mem_cons.mp hx with h' | h'
    · subst x
      have := rs_nonneg hh
      grind
    · have := ih hh h'
      grind

theorem rs_pos {xs : List α} {f : α → Rat} (h : 0 < rs xs f) :
    ∃ x ∈ xs, 0 < f x := by
  apply Classical.byContradiction
  intro no
  have hneg : rs xs f ≤ rs xs (fun _ => 0) := by
    apply rs_mono
    intro x hx
    have hn : ¬0 < f x := fun hp => no ⟨x,hx,hp⟩
    grind
  rw [rs_zero] at hneg
  grind

theorem rs_const (xs : List α) (c : Rat) : rs xs (fun _ => c) = (xs.length:Rat)*c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [rs_cons,List.length_cons,Rat.natCast_add,ih]
    grind

theorem rs_add (xs : List α) (f g : α → Rat) :
    rs xs (fun x => f x + g x) = rs xs f + rs xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [rs_cons,rs_cons,rs_cons,ih]; grind

theorem rs_sub (xs : List α) (f g : α → Rat) :
    rs xs (fun x => f x - g x) = rs xs f - rs xs g := by
  induction xs with
  | nil => rw [rs_nil,rs_nil,rs_nil]; grind
  | cons a xs ih => rw [rs_cons,rs_cons,rs_cons,ih]; grind

theorem rs_mul (xs : List α) (f : α → Rat) (c : Rat) :
    rs xs (fun x => f x * c) = rs xs f * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [rs_cons,rs_cons,ih]; grind

theorem rs_smul (xs : List α) (c : Rat) (f : α → Rat) :
    rs xs (fun x => c * f x) = c * rs xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [rs_cons,rs_cons,ih]; grind

theorem rs_append (xs ys : List α) (f : α → Rat) :
    rs (xs ++ ys) f = rs xs f + rs ys f := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.cons_append,rs_cons,ih,rs_cons]; grind

theorem rs_map (xs : List α) (p : α → β) (f : β → Rat) :
    rs (xs.map p) f = rs xs (fun x => f (p x)) := by simp [rs,Function.comp_def]

theorem rs_swap (xs : List α) (ys : List β) (f : α → β → Rat) :
    rs xs (fun x => rs ys (f x)) = rs ys (fun y => rs xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [rs_cons,ih,rs_add]

theorem rs_ind (xs : List α) (p : α → Bool) :
    rs xs (fun x => ind (p x)) = ((xs.filter p).length:Rat) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [rs_cons,ih,List.filter_cons]
    cases h : p a <;> simp [Rat.natCast_add] <;> grind

theorem rs_single {xs : List α} (hn : xs.Nodup) {f : α → Rat} {a : α}
    (ha : a ∈ xs) (h : ∀ x ∈ xs, x ≠ a → f x = 0) : rs xs f = f a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [rs_cons]
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hn
    have h' : ∀ x ∈ xs, x ≠ a → f x = 0 := fun x hx => h x (by simp [hx])
    rcases List.mem_cons.mp ha with he | hm
    · subst b
      have hx := rs_eq_zero (xs:=xs) (f:=f) (fun x hx => h' x hx (by intro e; subst x; contradiction))
      simp [hx]
    · have hb := h b (by simp) (by intro e; subst b; contradiction)
      rw [hb,ih h₂ hm h',Rat.zero_add]

theorem nodup_indices {n : Nat} : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [List.getElem_finRange, List.getElem_finRange]
  intro he
  have : i = j := congrArg Fin.val he
  omega

theorem rs_filter (xs : List α) (p : α → Bool) (f : α → Rat) :
    rs (xs.filter p) f = rs xs (fun x => ind (p x)*f x) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [rs_cons,List.filter_cons]
    cases h : p a <;> simp [ih]

end ConstrainedForest

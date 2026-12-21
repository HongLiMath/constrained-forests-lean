import Placed
/-! A parametrized walk keeps repeated traversals and zero length
edges. Subdivision uses the arclength from the initial vertex. -/
set_option autoImplicit false
namespace ConstrainedForest
structure Leg (α : Type) where
  x : α
  y : α
  len : Rat

variable {α β : Type}
def span (xs : List (Leg α)) := rs xs Leg.len

@[simp] theorem span_nil : span ([] : List (Leg α)) = 0 := rfl
@[simp] theorem span_cons (i : Leg α) (xs : List (Leg α)) :
    span (i::xs) = i.len + span xs := rfl
theorem span_append (xs ys : List (Leg α)) :
    span (xs ++ ys) = span xs + span ys := rs_append _ _ _

inductive Walk (R : Leg α → Prop) : α → List (Leg α) → α → Prop
  | nil (x : α) : Walk R x [] x
  | cons {i : Leg α} {xs : List (Leg α)} {z : α} (ok : R i) (tail : Walk R i.y xs z) :
      Walk R i.x (i::xs) z

namespace Walk
variable {R S : Leg α → Prop} {x y z : α} {xs ys : List (Leg α)}
theorem one {i : Leg α} (hi : R i) : Walk R i.x [i] i.y := .cons hi (.nil _)
theorem append (h : Walk R x xs y) (k : Walk R y ys z) : Walk R x (xs ++ ys) z := by
  induction h with
  | nil => exact k
  | cons hi _ ih => exact .cons hi (ih k)

theorem weaken (h : Walk R x xs y) (hs : ∀ i ∈ xs, R i → S i) : Walk S x xs y := by
  induction h with
  | nil => exact .nil _
  | cons hi _ ih =>
    exact .cons (hs _ List.mem_cons_self hi)
      (ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)))
theorem each (h : Walk R x xs y) : ∀ i ∈ xs, R i := by
  induction h with
  | nil => simp
  | cons hi _ ih =>
    intro i he
    rcases List.mem_cons.mp he with rfl | he
    · exact hi
    · exact ih _ he

theorem split (h : Walk R x xs y) {as bs : List (Leg α)} (he : xs = as ++ bs) :
    ∃ a, Walk R x as a ∧ Walk R a bs y := by
  induction h generalizing as with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨_,.nil _,.nil _⟩
  | @cons i xs z hi ht ih =>
    cases as with
    | nil => exact ⟨_,.nil _,by rw [List.nil_append] at he; rw [← he]; exact Walk.cons hi ht⟩
    | cons b as =>
      obtain ⟨rfl,hb⟩ := List.cons.inj he
      obtain ⟨a,ha,hk⟩ := ih hb
      exact ⟨a,.cons hi ha,hk⟩

theorem through (h : Walk R x xs y) {as bs : List (Leg α)} {i : Leg α}
    (he : xs = as ++ i::bs) : Walk R x as i.x ∧ R i ∧ Walk R i.y bs y := by
  obtain ⟨a,ha,hb⟩ := h.split he
  cases hb with
  | cons hi ht => exact ⟨ha,hi,ht⟩

theorem toll (h : Walk R x xs y) (f : α → Rat) (c : Leg α → Rat)
    (hc : ∀ i ∈ xs, R i → f i.y ≤ f i.x + c i) : f y ≤ f x + rs xs c := by
  induction h with
  | nil => rw [rs_nil,Rat.add_zero]; exact Rat.le_refl
  | cons hi _ ih =>
    have h0 := hc _ List.mem_cons_self hi
    have h1 := ih (fun _ h => hc _ (List.mem_cons_of_mem _ h))
    rw [rs_cons,← Rat.add_assoc]
    exact Rat.le_trans h1 (Rat.add_le_add_right.mpr h0)

theorem telescope (h : Walk R x xs y) (f : α → Rat) :
    rs xs (fun i => f i.y - f i.x) = f y - f x := by
  induction h with
  | nil => rw [rs_nil]; grind
  | cons _ _ ih => rw [rs_cons,ih]; grind
end Walk

def lay (g : Rat → Leg α → List β) (t : Rat) : List (Leg α) → List β
  | [] => []
  | i::is => g t i ++ lay g (t+i.len) is

theorem lay_append (g : Rat → Leg α → List β) (t : Rat) (xs ys : List (Leg α)) :
    lay g t (xs ++ ys) = lay g t xs ++ lay g (t+span xs) ys := by
  induction xs generalizing t with
  | nil => simp [lay]
  | cons i xs ih => simp only [List.cons_append,lay,ih,List.append_assoc,span_cons,Rat.add_assoc]

theorem mem_lay {g : Rat → Leg α → List β} {t : Rat} {xs : List (Leg α)} {b : β} :
    b ∈ lay g t xs ↔ ∃ as i bs, xs = as ++ i::bs ∧ b ∈ g (t+span as) i := by
  constructor
  · induction xs generalizing t with
    | nil => simp [lay]
    | cons i xs ih =>
      rw [lay,List.mem_append]
      rintro (hb|hb)
      · exact ⟨[],i,xs,rfl,by simpa using hb⟩
      · obtain ⟨as,k,bs,rfl,hk⟩ := ih hb
        exact ⟨i::as,k,bs,rfl,by rwa [span_cons,← Rat.add_assoc]⟩
  · rintro ⟨as,i,bs,rfl,hb⟩
    rw [lay_append,lay]
    exact List.mem_append_right _ (List.mem_append_left _ hb)
end ConstrainedForest

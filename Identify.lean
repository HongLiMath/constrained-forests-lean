import BeforeTriple
/-! Shortest-path closure after one pair of sites is made free.
A shortest connection either avoids the new hub or visits it once. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
def least (x y : Rat) := if x ≤ y then x else y

theorem least_left (x y : Rat) : least x y ≤ x := by unfold least; split <;> grind
theorem least_right (x y : Rat) : least x y ≤ y := by unfold least; split <;> grind
theorem least_bound {x y z : Rat} (h : z ≤ x) (k : z ≤ y) : z ≤ least x y := by
  unfold least; split <;> assumption
theorem least_lt {x y z : Rat} : least x y < z ↔ x < z ∨ y < z := by
  unfold least; split <;> grind

theorem triangle_hub {x y z p q r : Rat} (hn : 0 ≤ q)
    (ht : z ≤ x+y) (h1 : p ≤ x+q) (h2 : r ≤ y+q) :
    least z (p+r) ≤ least x (p+q) + least y (q+r) := by
  have := least_left z (p+r)
  have := least_right z (p+r)
  generalize least z (p+r) = t at *
  unfold least
  split <;> split <;> grind

variable {n : Nat} (d : Table n) (a b : Fin n)
def closer (x : Fin n) := if d x a ≤ d x b then a else b
def toPair (x : Fin n) := d x (closer d a b x)

theorem closer_either (x : Fin n) : closer d a b x = a ∨ closer d a b x = b := by
  unfold closer; split <;> simp
theorem toPair_bound (x : Fin n) : toPair d a b x ≤ d x a ∧ toPair d a b x ≤ d x b := by
  unfold toPair closer
  split <;> grind

def viaHub (x y : Fin n) := toPair d a b x + toPair d a b y
def collapsed : Table n := fun x y => least (d x y) (viaHub d a b x y)
theorem reduced (x y : Fin n) : collapsed d a b x y ≤ d x y := least_left _ _
theorem closer_mem {V : BSet (Fin n)} (ha : V a = true) (hb : V b = true)
    (x : Fin n) : V (closer d a b x) = true := by
  rcases closer_either d a b x with hx | hx <;> rw [hx] <;> assumption

theorem toPair_nonneg {V : BSet (Fin n)} (hn : Nonneg V d)
    (ha : V a = true) (hb : V b = true) {x : Fin n} (hx : V x = true) : 0 ≤ toPair d a b x :=
  hn _ _ hx (closer_mem d a b ha hb x)

theorem collapsed_nn {V : BSet (Fin n)} (hn : Nonneg V d) (ha : V a = true) (hb : V b = true) :
    Nonneg V (collapsed d a b) := by
  intro x y hx hy
  apply least_bound (hn _ _ hx hy)
  have := toPair_nonneg d a b hn ha hb hx
  have := toPair_nonneg d a b hn ha hb hy
  unfold viaHub
  grind

theorem zeroed {V : BSet (Fin n)} (hn : Nonneg V d) (ha : V a = true) (hb : V b = true)
    (h1 : d a a = 0) (h2 : d b b = 0) : collapsed d a b a b = 0 := by
  apply Rat.le_antisymm _ (collapsed_nn d a b hn ha hb a b ha hb)
  apply Rat.le_trans (least_right _ _)
  have := (toPair_bound d a b a).1
  have := (toPair_bound d a b b).2
  unfold viaHub
  grind

theorem toPair_tri {V : BSet (Fin n)}
    (ht : ∀ {x y z}, V x = true → V y = true → V z = true → d x z ≤ d x y+d y z)
    (ha : V a = true) (hb : V b = true) {x y : Fin n} (hx : V x = true) (hy : V y = true) :
    toPair d a b x ≤ d x y + toPair d a b y := by
  apply Rat.le_trans _ (show d x (closer d a b y) ≤ d x y + toPair d a b y from
    ht hx hy (closer_mem d a b ha hb y))
  rcases closer_either d a b y with he | he
  · rw [he]; exact (toPair_bound d a b x).1
  · rw [he]; exact (toPair_bound d a b x).2

end ConstrainedForest.Kruskal

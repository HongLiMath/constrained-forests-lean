import ShoreWindow
/-! Partition the links crossing one interval between two bottomless rectangles. -/
set_option autoImplicit false
namespace ConstrainedForest.Circular
open BSet FG Rect
variable {α β : Type} (V : List α) (r : α → Nat) (P : List β) (e : β → Edge α)
  (c w : β → Rat) (t : Rat) (U : List (BSet α))

def lo (p : β) := min (r (e p).1) (r (e p).2)
def hi (p : β) := max (r (e p).1) (r (e p).2)
def horiz (b : Bool) (p : β) := if b then lo r e p else hi r e p
def vert (b : Bool) (p : β) := if b then size V r-hi r e p else lo r e p+1
def box (b : Bool) (A : BSet α) : Box :=
  let W := segment V r A
  ⟨W.1,W.2,if b then size V r-W.2 else W.1⟩
def sees (b : Bool) (A : BSet α) := hit (horiz r e b) (vert V r e b) (box V r b A)
def weight (b : Bool) (A : BSet α) := rs P (fun p => w p*ind (sees V r e b A p))
def mass (A : BSet α) := rs P (fun p => w p*ind (straddles A (e p)))

variable {V r P e c w t U} {A : BSet α} {p : β} {x y z : α} {b : Bool} {W : Window}

theorem coord_bound (r : α → Nat) (hp : (e p).1 ∈ V ∧ (e p).2 ∈ V) (b : Bool) :
    horiz r e b p < size V r := by
  have := rank_in r hp.1
  have := rank_in r hp.2
  unfold horiz lo hi
  split <;> omega

theorem code_split {l u m i j : Nat} {a b : Bool} (hm : u ≤ m) (hi : i < m) (hj : j < m)
    (ha : a=true ↔ l ≤ i ∧ i < u) (hb : b=true ↔ l ≤ j ∧ j < u) :
    ind (a != b) =
    ind (decide (l ≤ min i j ∧ min i j < u ∧ m - max i j ≤ m-u))+
    ind (decide (l ≤ max i j ∧ max i j < u ∧ min i j+1 ≤ l)) := by
  unfold ind
  cases a <;> cases b <;> simp only [decide_eq_true_iff] at *
  all_goals split <;> split <;> split <;> first | decide | omega | grind

theorem point_split (h : ConvexOn V r A) (hp : (e p).1 ∈ V ∧ (e p).2 ∈ V) :
    ind (straddles A (e p)) =
      ind (sees V r e true A p)+ind (sees V r e false A p) := by
  obtain ⟨hu,hh⟩ := bounds h
  exact code_split hu (rank_in r hp.1) (rank_in r hp.2) (hh _ hp.1) (hh _ hp.2)

theorem loads (h : ConvexOn V r A) (hs : ∀ p ∈ P, (e p).1 ∈ V ∧ (e p).2 ∈ V) :
    mass P e w A=weight V r P e w true A + weight V r P e w false A := by
  unfold mass weight
  rw [← rs_add]
  apply rs_congr
  intro p hp
  rw [point_split h (hs p hp),Rat.mul_add]

theorem sound (h : ConvexOn V r A) (hp : (e p).1 ∈ V ∧ (e p).2 ∈ V)
    (hh : sees V r e b A p=true) : A (e p).1 ≠ A (e p).2 := by
  intro he
  have ht := point_split h hp
  have hl := ind_nonneg (sees V r e true A p)
  have hr := ind_nonneg (sees V r e false A p)
  simp only [straddles,he,bne_self_eq_false,ind_false] at ht
  cases b <;> rw [hh,ind_true] at ht <;> grind
end ConstrainedForest.Circular

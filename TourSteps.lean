import TourOracle
/-! A walk crossing a cut at most twice visits the shore opposite its starting point consecutively. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def crossed (X : BSet α) (a b : α) := (X a != X b).toNat

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {bs : List α} {a : α} {i j k : Nat}

theorem dist_bool (X : BSet α) (x y a : α) :
    crossed X x a ≤ crossed X x y + crossed X y a := by
  unfold crossed
  cases X x <;> cases X y <;> cases X a <;> decide

theorem hop (h : bs[i]? = some x) (a : α) (X : BSet α) :
    crossed X a x ≤ width (steps a bs) X := by
  induction bs generalizing i a with
  | nil => simp at h
  | cons b bs ih =>
    rw [steps,width_cons]
    change _ ≤ crossed X a b + _
    cases i with
    | zero => simp at h; subst b;omega
    | succ i =>
      have := ih (i:=i) (by simpa using h) b
      have := dist_bool X a b x
      omega

theorem two_hops (hi : bs[i]?=some x) (hj : bs[j]?=some y) (hij : i ≤ j) (a : α) (X : BSet α) :
    crossed X a x + crossed X x y ≤ width (steps a bs) X := by
  induction bs generalizing i j a with
  | nil => simp at hi
  | cons b bs ih =>
    rw [steps,width_cons]
    change _ ≤ crossed X a b + _
    cases i with
    | zero =>
      simp at hi;subst b
      cases j with
      | zero => simp at hj;subst y;simp [crossed]
      | succ j => exact Nat.add_le_add_left (hop (bs:=bs) (i:=j) (by simpa using hj) x X) _
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have := ih (i:=i) (j:=j) (by simpa using hi) (by simpa using hj) (by omega) b
        have := dist_bool X a b x
        omega

theorem three_hops (hi : bs[i]?=some x) (hj : bs[j]?=some y) (hk : bs[k]?=some z)
    (hij : i ≤ j) (hjk : j ≤ k) (a : α) (X : BSet α) :
    crossed X a x + crossed X x y + crossed X y z ≤ width (steps a bs) X := by
  induction bs generalizing i j k a with
  | nil => simp at hi
  | cons b bs ih =>
    rw [steps,width_cons]
    change _ ≤ crossed X a b + _
    cases i with
    | zero =>
      simp at hi;subst b
      rw [Nat.add_assoc]
      cases j with
      | zero =>
        simp at hj;subst y
        cases k with
        | zero => simp at hk;subst z;simp [crossed]
        | succ k =>
          have := hop (bs:=bs) (i:=k) (by simpa using hk) x X
          simp [crossed] at this ⊢
          exact this
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          exact Nat.add_le_add_left (two_hops (bs:=bs) (i:=j) (j:=k) (by simpa using hj)
            (by simpa using hk) (by omega) x X) _
    | succ i =>
      cases j <;> cases k
      all_goals try omega
      rename_i j k
      have := ih (i:=i) (j:=j) (k:=k) (by simpa using hi) (by simpa using hj)
        (by simpa using hk) (by omega) (by omega) b
      have := dist_bool X a b x
      omega
end ConstrainedForest.FG

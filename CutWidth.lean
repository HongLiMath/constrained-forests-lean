import GraphBridge
/-! The integer width and incidence count of a cut in an undirected multigraph. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def width := (G.filter (straddles X)).length
def incidence : Graph α → BSet α → Nat
  | [],_ => 0
  | e::T,A => (A e.1).toNat+(A e.2).toNat+incidence T A

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

@[simp] theorem width_nil (X : BSet α) : width [] X = 0 := rfl
@[simp] theorem inc_nil (X : BSet α) : incidence [] X = 0 := rfl
theorem width_cons (e : Edge α) (G : Graph α) (X : BSet α) :
    width (e::G) X = (straddles X e).toNat + width G X := by
  unfold width
  rw [List.filter_cons]
  cases straddles X e <;> simp [Nat.add_comm]

@[simp] theorem width_append (G T : Graph α) (X : BSet α) :
    width (G++T) X = width G X + width T X := by simp [width]
theorem width_cast (G : Graph α) (X : BSet α) :
    (width G X:Rat) = rs G (fun e => ind (straddles X e)) := (rs_ind G _).symm

theorem stable_iff : Stable G X ↔ width G X = 0 := by
  simp only [width,List.length_eq_zero_iff,List.filter_eq_nil_iff,Stable,straddles]
  grind

theorem width_compl (G : Graph α) (X : BSet α) :
    width G (compl X) = width G X := by
  have h : straddles (compl X) = straddles X := by
    funext e; unfold straddles compl; cases X e.1 <;> cases X e.2 <;> rfl
  simp [width,h]

theorem parity (G : Graph α) (X : BSet α) :
    incidence G X % 2 = width G X % 2 := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    rw [width_cons,incidence]
    unfold straddles
    cases X e.1 <;> cases X e.2 <;> simp [Bool.toNat] <;> omega

theorem inc_modular (G : Graph α) (X Y : BSet α) :
    incidence G (cup X Y)+incidence G (cap X Y)=incidence G X+incidence G Y := by
  have h (u : α) : ((cup X Y) u).toNat+((cap X Y) u).toNat=(X u).toNat+(Y u).toNat := by
    unfold cup cap; cases X u <;> cases Y u <;> rfl
  induction G with
  | nil => rfl
  | cons e G ih =>
    simp only [incidence]
    have := h e.1;have := h e.2; omega

theorem width_submodular (G : Graph α) (X Y : BSet α) :
    width G (cup X Y)+width G (cap X Y) ≤ width G X+width G Y := by
  induction G with
  | nil => exact Nat.le_refl _
  | cons e G ih =>
    have h : (straddles (cup X Y) e).toNat+(straddles (cap X Y) e).toNat ≤
        (straddles X e).toNat+(straddles Y e).toNat := by
      unfold straddles cup cap
      cases X e.1 <;> cases X e.2 <;> cases Y e.1 <;> cases Y e.2 <;> decide
    simp only [width_cons]
    omega
end ConstrainedForest.FG

import PinCosts
/-! Four reachability bits record the types available on the two sides. Their changes are paid by the rank increase and the backward changes. -/
set_option autoImplicit false
namespace ConstrainedForest.FourWay
open Paint
variable {α : Type} {R : Leg α → Prop} {x y z : α} {es : List (Leg α)} {b c : Bool}

structure Types where
  left : Bool → Bool
  right : Bool → Bool

def lColor (b : Bool) : Color 2 := if b then some 0 else none
def rColor (b : Bool) : Color 2 := if b then some 1 else none
def Types.opened (P : Types) := P.left false=true ∧ P.left true=true
def Types.limited (P : Types) := P.opened → ¬(P.right false=true ∧ P.right true=true)
def Types.tone (P : Types) :=
  if P.left false != P.left true then lColor (P.left true)
  else if P.right false != P.right true then rColor (P.right true) else none

def Types.forward (P Q : Types) :=
  (∀ b, P.left b=true → Q.left b=true) ∧ (∀ b, Q.right b=true → P.right b=true)
def dropBit (a b : Bool) := ind (a && !b)
def Types.flaws (P Q : Types) :=
  dropBit (P.left false) (Q.left false)+dropBit (P.left true) (Q.left true)+
  dropBit (Q.right false) (P.right false)+dropBit (Q.right true) (P.right true)
def Types.rank (P : Types) := ind (P.left false)+ind (P.left true)+ind (!P.right false)+ind (!P.right true)
def faults (F : α → Types) (e : Leg α) := (F e.x).flaws (F e.y)
def tones (F : α → Types) (a : α) := (F a).tone

namespace Types
variable (P Q : Types)

theorem flaws_nn : 0≤P.flaws Q :=
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _))
    (ind_nonneg _)
theorem rank_range : 0≤P.rank ∧ P.rank≤4 := by
  unfold rank
  have ha := ind_le (P.left false)
  have hb := ind_le (P.left true)
  have hc := ind_le (!P.right false)
  have hd := ind_le (!P.right true)
  exact ⟨Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (ind_nonneg _) (ind_nonneg _))
    (ind_nonneg _)) (ind_nonneg _),by grind⟩

theorem bit_step (a b : Bool) : ink a b + ind a = ind b+2*dropBit a b ∧
    ink a b + ind (!b) = ind (!a)+2*dropBit a b := by
  cases a <;> cases b <;> decide +kernel

theorem bit_order (a b : Bool) (he : dropBit a b<1) : a=true → b=true := by
  cases a <;> cases b <;> first | decide +kernel | exact False.elim (Rat.lt_irrefl he)

theorem progress (he : P.flaws Q<1) : P.forward Q := by
  have hn (a b : Bool) : 0≤dropBit a b := ind_nonneg _
  have ha := hn (P.left false) (Q.left false)
  have hb := hn (P.left true) (Q.left true)
  have hc := hn (Q.right false) (P.right false)
  have hd := hn (Q.right true) (P.right true)
  unfold flaws at he
  constructor <;> intro b <;> cases b <;> apply bit_order <;> grind

theorem forward_open (h : P.forward Q) (hu : P.opened) : Q.opened :=
  ⟨h.1 _ hu.1,h.1 _ hu.2⟩

theorem unique_left (h : P.left b=true) (hu : ¬P.opened) : P.tone=lColor b := by
  unfold tone
  unfold opened at hu
  cases b <;> cases h1 : P.left false <;> cases h2 : P.left true <;> grind

theorem unique_right (h : P.right b=true) (hu : P.opened) (hs : P.limited) : P.tone=rColor b := by
  have he := hs hu
  simp only [tone,hu.1,hu.2,bne_self_eq_false,Bool.false_eq_true,if_false]
  cases b <;> cases h1 : P.right false <;> cases h2 : P.right true <;> grind
end Types
end ConstrainedForest.FourWay

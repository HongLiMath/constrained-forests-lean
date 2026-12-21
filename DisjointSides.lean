import Pinned
/-! Posimodularity makes inclusion-minimal extensions compatible. -/
set_option autoImplicit false
namespace ConstrainedForest.Trace
open Planar BSet
variable {α : Type} {n : Nat} {P X Y : Mask n} {site : Fin n → α}
    {G : List (Leg α)} {C : CutSolver α}

theorem posi_bits (a b c d : Bool) :
    ind ((a && !c) != (b && !d)) + ind ((c && !a) != (d && !b)) ≤
    ind (a != b) + ind (c != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
theorem posi (G : List (Leg α)) (A B : BSet α) :
    hits G (diff A B) + hits G (diff B A) ≤ hits G A + hits G B := by
  unfold hits
  rw [← rs_add,← rs_add]
  exact rs_mono (fun _ _ => posi_bits _ _ _ _)
theorem minus_matches {A B : BSet α} (ha : matchesAt P site X A)
    (hb : matchesAt P site Y B) (hd : ∀ i, P i = true → X i = true → Y i = false) :
    matchesAt P site X (diff A B) := by
  intro i hi
  rw [diff,ha _ hi,hb _ hi]
  cases he : X i with
  | false => rfl
  | true => rw [hd _ hi he]; rfl

theorem separate (hc : MinSource C) (hi : ∀ a b, site a = site b → a=b)
    (hd : ∀ i, P i = true → X i = true → Y i = false) (G : List (Leg α)) :
    disj (side P site G C X) (side P site G C Y) := by
  have hx := fixed hc hi P X G
  have hy := fixed hc hi P Y G
  have ha := extends_min (G:=G) hc (minus_matches hx hy hd)
  have hb := extends_min (G:=G) hc (minus_matches hy hx (by
    intro i hi hy
    cases he : X i
    · rfl
    · exact False.elim (by rw [hd _ hi he] at hy; contradiction)))
  have ht := posi G (side P site G C X) (side P site G C Y)
  have hk := ha.2.2 (by
    have := hb.2.1
    unfold value at *
    exact (show ∀ x y a b : Rat, a+b ≤ x+y → y ≤ b → a ≤ x by intros; grind) _ _ _ _ ht this)
  intro x h
  have he := hk _ h
  simpa [diff,h] using he
end ConstrainedForest.Trace

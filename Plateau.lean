import GreenBalls
/-! A flat extension on the balls occupied by green walks.
It gives the restricted price bound without needing a quotient graph. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

def setback (p t : Rat) := 2*posPart (t-2*p)
theorem setback_flat {p t : Rat} (h : t ≤ 2*p) : setback p t = 0 := by
  have he := Rat.le_antisymm (posPart_le Rat.le_refl (show t-2*p ≤ 0 by grind))
    (posPart_bounds _).1
  rw [setback,he,Rat.mul_zero]
theorem setback_move {p x y l : Rat} (hl : 0 ≤ l) (he : x ≤ l+y) :
    setback p x ≤ 2*l+setback p y := by
  have hb := posPart_bounds (y-2*p)
  have hh := posPart_le (Rat.add_nonneg hl hb.1)
    (show x-2*p ≤ l+posPart (y-2*p) by grind)
  unfold setback; grind
theorem setback_covers {p x y z v : Rat} (hx : x ≤ 2*p) (hz : z ≤ x+y) (hv : v ≤ z)
    (he : z ≤ 10*p → v = 0) : v ≤ setback p y := by
  have := posPart_bounds (y-2*p)
  unfold setback
  by_cases ht : z ≤ 10*p
  · rw [he ht]; grind
  · grind

variable {n : Nat} {P Q : BSet (Fin n)} {u d : Table n} {p l : Rat} {a b : Fin n}
    {f g : Fin n → Rat}

structure ShortQuotient (P : BSet (Fin n)) (d u : Table n) (p : Rat) : Prop extends Pseudo P u where
  bounded : ∀ a b, P a = true → P b = true → u a b ≤ d a b
  vanish : ∀ a b, P a = true → P b = true → d a b ≤ 10*p → u a b = 0

def plateau (P : BSet (Fin n)) (u : Table n) (p : Rat) (a : Fin n) (f : Fin n → Rat) :=
  depth P (fun c => u a c + setback p (f c))

theorem plateau_flat (h : ShortQuotient Q d u p) (hs : BSet.sub Q P)
    (ha : Q a = true) (hb : Q b = true) (hf : Profile P d f)
    (he : f b ≤ 2*p) : plateau Q u p a f = u a b := by
  have ht := depth_le (fun c => u a c + setback p (f c)) hb
  dsimp only at ht
  rw [setback_flat he,Rat.add_zero] at ht
  refine Rat.le_antisymm ht ?_
  obtain ⟨c,hc,hi,_⟩ := nearest ⟨b,hb⟩ (fun c => u a c+setback p (f c))
  rw [plateau,hi]
  apply Rat.le_trans (h.tri ha hc hb)
  apply Rat.add_le_add_left.mpr
  rw [h.symm hc hb]
  exact setback_covers he (hf.path (hs _ hb) (hs _ hc)) (h.bounded _ _ hb hc) (h.vanish _ _ hb hc)

theorem plateau_shift (ha : P a = true) (u : Table n) (p : Rat)
    (hl : 0 ≤ l) (he : Close P f g l) :
    plateau P u p a f ≤ 2*l + plateau P u p a g := by
  apply Close.shift _ ⟨a,ha⟩
  intro c hc
  have h1 := setback_move (p:=p) hl (he _ hc).1
  have h2 := setback_move (p:=p) hl (he _ hc).2
  grind
theorem plateau_gap (ha : P a = true) (u : Table n) (p : Rat)
    (hl : 0 ≤ l) (he : Close P f g l) :
    gap (plateau P u p a f) (plateau P u p a g) ≤ 2*l :=
  gap_shift ⟨plateau_shift ha u p hl he,plateau_shift ha u p hl he.symm⟩
end ConstrainedForest

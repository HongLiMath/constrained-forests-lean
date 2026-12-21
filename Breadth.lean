import IntegerUnits
/-! The external breadth-first diameter theorem and the internal
padding argument. Each offset is a multiple of one sixteenth of the
band width. No independence between components is required. -/
set_option autoImplicit false
namespace ConstrainedForest.Planar
open Rounding
abbrev Shift := Fin 16
def bucket (k r : Nat) := r/(50*k)
def band (k : Nat) (i : Shift) (r : Nat) := (bucket k r+i.val)/16
def safe (i : Shift) := decide (1 ≤ i.val ∧ i.val ≤ 14)
def buffered (k r : Nat) (i : Shift) := safe (rotate (bucket k r : Int) i)
def shifts := List.finRange 16

theorem buffered_total (k r : Nat) : rs shifts (fun i => ind (buffered k r i)) = 14 := by
  unfold shifts buffered
  rw [rotation_sum _ (fun i : Shift => ind (safe i))]
  decide +kernel

theorem bucket_step {k s t : Nat} (hk : 0 < k) (h : t ≤ s+24*k) :
    bucket k t ≤ bucket k s+1 := by
  have hp : 0 < 50*k := by omega
  have hu : s < (s/(50*k)+1)*(50*k) := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  unfold bucket
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.succ_mul]
  omega

theorem safe_band {k s t : Nat} {i : Shift} (hk : 0 < k) (h : buffered k s i = true)
    (hl : t ≤ s+24*k) (hr : s ≤ t+24*k) : band k i s = band k i t := by
  have hh := rotate_val (bucket k s : Int) i
  have ha := of_decide_eq_true h
  have hb := bucket_step hk hl
  have hc := bucket_step hk hr
  unfold band
  omega

variable {V : Type} {d : Hop V} {k : Nat}
abbrev Cluster (V : Type) := V → V → Prop
def initial (V : Type) : Cluster V := fun _ _ => True

structure Round (V : Type) where
  layer : V → Nat
  parts : Shift → Cluster V

structure Round.Valid (d : Hop V) (k : Nat) (C : Cluster V) (R : Round V) : Prop where
  eqv : ∀ i, Equivalence (R.parts i)
  rise : ∀ x y, C x y → adj d x y → R.layer y ≤ R.layer x+1 ∧ R.layer x ≤ R.layer y+1
  kept : ∀ i x y, C x y → adj d x y → band k i (R.layer x) = band k i (R.layer y) →
    R.parts i x y

/-- Konjevod--Ravi--Salman, Theorems 3.1--3.2, restricted to
planar graphs, three rounds, width 800 k and sixteen possible offsets.
The assertion concerns weak diameter for every choice of the offsets. -/
def KPR (π : Drawing) := ∀ {V : Type} {d : Hop V}, Plane π d → ∀ k : Nat, 0 < k →
    ∃ (A : Round V) (B : Shift → Round V) (C : Shift → Shift → Round V),
      A.Valid d k (initial V) ∧
      (∀ i, (B i).Valid d k (A.parts i)) ∧
      (∀ i j, (C i j).Valid d k ((B i).parts j)) ∧
      ∀ i j l x y, (C i j).parts l x y → d x y ≤ 36*(800*k)

def ball (d : Hop V) (k : Nat) (C : Cluster V) (x : V) := ∀ y, d x y ≤ 24*k → C x y

theorem Round.Valid.preserve {R : Round V} {C : Cluster V} (h : R.Valid d k C)
    (hd : Unit d) (hk : 0 < k) (hc : Equivalence C)
    {x : V} (hx : ball d k C x) {i : Shift} (hi : buffered k (R.layer x) i = true) :
    ball d k (R.parts i) x := by
  have hs : ∀ y, d x y ≤ 24*k → R.parts i x y ∧
      R.layer y ≤ R.layer x+d x y ∧ R.layer x ≤ R.layer y+d x y := by
    intro y
    induction he : d x y using Nat.strongRecOn generalizing y with
    | ind n ih =>
      intro hn
      by_cases ht : x=y
      · subst y; exact ⟨(h.eqv i).refl _,by omega,by omega⟩
      obtain ⟨z,hz,ha⟩ := hd.pred x y ht
      have hxy := hx y (by omega)
      have hxz := hx z (by omega)
      have hzy := hc.trans (hc.symm hxz) hxy
      obtain ⟨hp,hl,hr⟩ := ih (d x z) (by omega) z rfl (by omega)
      have := h.rise z y hzy ha
      have hz' := safe_band (t:=R.layer z) hk hi (by omega) (by omega)
      have hy' := safe_band (t:=R.layer y) hk hi (by omega) (by omega)
      exact ⟨(h.eqv i).trans hp (h.kept i z y hzy ha (hz'.symm.trans hy')),by omega,by omega⟩
  exact fun y hy => (hs _ hy).1
end ConstrainedForest.Planar

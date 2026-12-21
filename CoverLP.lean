import SplitMetric
/-! Fractional covering over ordered terminal pairs. The general solver
interface asks for rational primal feasibility and a matching dual. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Kruskal
abbrev CoverLP (α β : Type) :=
  List α → List β → (α → β → Rat) → (α → Rat) → (β → Rat) → (β → Rat)

/-- Standard rational LP theorem, for nonnegative covering matrices.
Identical repeated indices can be assigned their average values. -/
def StrongDuality {α β : Type} (L : CoverLP α β) :=
  ∀ xs ys M q c, (∀ x ∈ xs, ∀ y ∈ ys, 0 ≤ M x y) → (∀ y ∈ ys, 0 ≤ c y) →
    (∀ x ∈ xs, q x ≤ 0 ∨ ∃ y ∈ ys, 0 < M x y) →
    let z := L xs ys M q c
    (∀ y ∈ ys, 0 ≤ z y) ∧ (∀ x ∈ xs, q x ≤ rs ys (fun y => M x y*z y)) ∧
    ∃ w : α → Rat, (∀ x ∈ xs, 0 ≤ w x) ∧
      (∀ y ∈ ys, rs xs (fun x => w x*M x y) ≤ c y) ∧
      rs ys (fun y => z y*c y) = rs xs (fun x => w x*q x)

abbrev Links (n : Nat) := List (Leg (Fin n))
abbrev PairLP (n : Nat) := CoverLP (Mask n) (Fin n × Fin n)
variable {α : Type} {n : Nat}
def legal (P : Mask n) (z : Links n) :=
  ∀ e ∈ z, P e.x = true ∧ P e.y = true ∧ 0 ≤ e.len
def bill (d : Table n) (z : Links n) := rs z (fun e => e.len*d e.x e.y)

namespace Trace
def columns (P : Mask n) := (allPairs n).filter (fun p => P p.1 && P p.2)
def matrix (X : Mask n) (p : Fin n × Fin n) := ind (X p.1 != X p.2)
def solve (P : Mask n) (d : Table n) (site : Fin n → α) (G : List (Leg α))
    (C : CutSolver α) (L : PairLP n) (xs : List (Mask n)) :=
  L xs (columns P) matrix (value P site G C) (fun p => d p.1 p.2)
def links (P : Mask n) (z : Fin n × Fin n → Rat) : Links n :=
  (columns P).map fun p => ⟨p.1,p.2,z p⟩
variable {P : Mask n} {d : Table n} {p : Fin n × Fin n} {site : Fin n → α}
    {G : List (Leg α)} {C : CutSolver α} {L : PairLP n}

theorem in_columns : p ∈ columns P ↔ P p.1 = true ∧ P p.2 = true := by
  obtain ⟨a,b⟩ := p
  simp [columns,allPairs,mem_all]

theorem coverable (hc : MinSource C) (hn : ∃ a, P a = true)
    (site : Fin n → α) (G : List (Leg α)) (X : Mask n) :
    value P site G C X ≤ 0 ∨ ∃ p ∈ columns P, 0 < matrix X p := by
  obtain ⟨a,ha⟩ := hn
  by_cases hh : ∀ b, P b = true → X a = X b
  · left
    have he : matchesAt P site X (fun _ => X a) := hh
    have ht := (extends_min (G:=G) hc he).2.1
    simpa [hits] using ht
  · right
    apply Classical.byContradiction
    intro no
    apply hh
    intro b hb
    by_cases h : X a = X b
    · exact h
    apply False.elim
    apply no
    refine ⟨(a,b),in_columns.mpr ⟨ha,hb⟩,?_⟩
    change 0 < ind (X a != X b)
    rw [show (X a != X b) = true by grind,ind_true]
    decide +kernel

theorem solved (hc : MinSource C) (hl : StrongDuality L)
    (hn : ∃ a, P a = true) (hd : ∀ a b, P a = true → P b = true → 0 ≤ d a b)
    (site : Fin n → α) (G : List (Leg α)) (xs : List (Mask n)) :
    let z := links P (solve P d site G C L xs)
    legal P z ∧ (∀ X ∈ xs, value P site G C X ≤ boundary z X) ∧
    ∃ w : Mask n → Rat, (∀ X ∈ xs, 0 ≤ w X) ∧
      (∀ a b, P a = true → P b = true → splitDist xs w a b ≤ d a b) ∧
      bill d z = rs xs (fun X => w X*value P site G C X) := by
  obtain ⟨hz,hq,w,hw,ht,he⟩ := hl xs (columns P) matrix (value P site G C)
    (fun p => d p.1 p.2) (fun _ _ _ _ => ind_nonneg _)
    (fun _ h => hd _ _ (in_columns.mp h).1 (in_columns.mp h).2)
    (fun X _ => coverable hc hn site G X)
  refine ⟨?_,?_,w,hw,fun a b ha hb => ht (a,b) (in_columns.mpr ⟨ha,hb⟩),?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact ⟨(in_columns.mp hp).1,(in_columns.mp hp).2,hz p hp⟩
  · intro X hx
    rw [boundary,links,rs_map]
    exact hq _ hx
  · rw [bill,links,rs_map]
    exact he
end Trace
end ConstrainedForest

import ExtensionCost
/-! The standard minimum source-side s-t cut, with vertices pinned
by a finite list of side constraints. Costs on edges are capacities. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Planar
variable {α : Type} {n : Nat}
def boundary (G : List (Leg α)) (X : BSet α) :=
  rs G (fun e => ind (X e.x != X e.y)*e.len)
def pinned (r : List (α × Bool)) (X : BSet α) := ∀ p ∈ r, X p.1 = p.2
abbrev CutSolver (α : Type) := List (Leg α) → List (α × Bool) → BSet α

/-- External max-flow/min-cut theorem, using residual reachability. -/
def MinSource (C : CutSolver α) : Prop :=
  ∀ G r, (∀ e ∈ G, 0 ≤ e.len) →
    ∀ X, pinned r X → pinned r (C G r) ∧ boundary G (C G r) ≤ boundary G X ∧
      (boundary G X ≤ boundary G (C G r) → sub (C G r) X)

namespace Trace
def hits (G : List (Leg α)) (X : BSet α) := rs G (fun e => ind (X e.x != X e.y))
def unitEdges (G : List (Leg α)) := G.map (fun e => Leg.mk e.x e.y 1)
theorem unit_boundary (G : List (Leg α)) (X : BSet α) :
    boundary (unitEdges G) X = hits G X := by simp [boundary,unitEdges,hits,rs_map]
theorem inflate_hits (k : Rat) (G : List (Leg α)) (X : BSet α) :
    hits (inflate k G) X = hits G X := by rw [hits,hits,inflate,rs_map]; rfl

variable (P : Mask n) (site : Fin n → α) (G : List (Leg α))
def constraints (X : Mask n) := ((List.finRange n).filter P).map fun a => (site a, X a)
def matchesAt (X : Mask n) (Y : BSet α) := ∀ a, P a = true → Y (site a) = X a
def side (C : CutSolver α) (X : Mask n) := C (unitEdges G) (constraints P site X)
def value (C : CutSolver α) (X : Mask n) := hits G (side P site G C X)

theorem matches_iff {X : Mask n} {Y : BSet α} :
    pinned (constraints P site X) Y ↔ matchesAt P site X Y := by
  simp [constraints,pinned,matchesAt,mem_all]

variable {P site G} {C : CutSolver α} {X : Mask n} {Y : BSet α}
theorem extends_min (hc : MinSource C) (hy : matchesAt P site X Y) :
    matchesAt P site X (side P site G C X) ∧ value P site G C X ≤ hits G Y ∧
      (hits G Y ≤ value P site G C X → sub (side P site G C X) Y) := by
  have hu : ∀ e ∈ unitEdges G, 0 ≤ e.len := by
    intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact (by decide +kernel : (0:Rat) ≤ 1)
  have hm := hc _ _ hu _ ((matches_iff P site).mpr hy)
  rw [matches_iff,unit_boundary,unit_boundary] at hm
  exact hm

theorem feasible (hi : ∀ a b, site a = site b → a=b) (P X : Mask n) :
    ∃ Y, matchesAt P site X Y := by
  classical
  refine ⟨fun x => decide (∃ a, site a = x ∧ X a = true),?_⟩
  intro a _
  simp [show (∃ b, site b = site a ∧ X b = true) ↔ X a = true from
    ⟨fun ⟨b,hb,hx⟩ => hi b a hb ▸ hx,fun h => ⟨a,rfl,h⟩⟩]

theorem fixed (hc : MinSource C) (hi : ∀ a b, site a = site b → a=b) (P X : Mask n)
    (G : List (Leg α)) : matchesAt P site X (side P site G C X) := by
  obtain ⟨_,hy⟩ := feasible hi P X
  exact (extends_min hc hy).1
end Trace
end ConstrainedForest

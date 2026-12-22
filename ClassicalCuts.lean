import Verified
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Both the cut tree and all three uses of a pinned minimum cut can use standard weighted graphs. This translation removes the proper function, the original prices and all local forest conditions from the external cut routines. -/
open BSet Instance
namespace Library
variable (I : Instance)
abbrev TreeRoutine := (n : Nat) → List (Leg (Fin n)) → List (BSet (Fin n))

def CutTreeTheorem (T : TreeRoutine) : Prop :=
  ∀ n (G : List (Leg (Fin n))), (∀ e ∈ G, 0 ≤ e.len) →
    let L := T n G
    L.length ≤ n ∧ laminar L ∧
    ∀ u v : Fin n, u ≠ v → ∃ A ∈ L, A u ≠ A v ∧
      ∀ S : BSet (Fin n), S u ≠ S v → boundary G A ≤ boundary G S

def weighted (y : I.Point) : List (Leg I.Vertex) :=
  (List.finRange I.m).map (fun j => ⟨I.left j,I.right j,y j⟩)
def requests (A B : I.Cut) :=
  (((List.finRange I.n).filter A).map (fun v => (v,true))) ++
  (((List.finRange I.n).filter B).map (fun v => (v,false)))
def atTree (T : List (Leg I.Vertex) → List I.Cut) (y : I.Point) := T (weighted I y)
def atCut (C : CutSolver I.Vertex) (y : I.Point) : I.PinCut :=
  fun A B => C (weighted I y) (requests I A B)
pt_derive weighted
pt_derive requests
pt_derive atTree
pt_derive atCut

theorem capacities (y : I.Point) (S : I.Cut) :
    boundary (weighted I y) S = I.capY y S := by
  rw [boundary,weighted,rs_map,I.capY_sum]
  apply rs_congr
  intro j _
  exact Rat.mul_comm .. 

theorem allowed {y : I.Point} (h : ∀ e, 0 ≤ y e) :
    ∀ q ∈ weighted I y, 0 ≤ q.len := by
  intro q hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  exact h j

theorem sides (A B X : I.Cut) : pinned (requests I A B) X ↔ I.pins A B X := by
  constructor
  · intro hp
    exact ⟨fun v hv => hp (v,true) (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨mem_all _,hv⟩,rfl⟩))),
      fun v hv => hp (v,false) (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨mem_all _,hv⟩,rfl⟩)))⟩
  intro h p hp
  rcases List.mem_append.mp hp with ha|hb
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact h.1 v (List.mem_filter.mp hv).2
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  exact h.2 v (List.mem_filter.mp hv).2

theorem pins {C : (α : Type) → CutSolver α} (h : ∀ α, MinSource (C α)) :
    MinimumCut (fun J => atCut J (C J.Vertex)) := by
  intro J y hy A B X hx
  obtain ⟨ha,hb,_⟩ := h J.Vertex _ (requests J A B) (allowed J hy) X ((sides J A B X).mpr hx)
  rw [capacities,capacities] at hb
  exact ⟨(sides J A B _).mp ha,hb⟩

theorem rooted {T : TreeRoutine} (h : CutTreeTheorem T) :
    GomoryHu (fun J => atTree J (T J.n)) := by
  intro J y hy
  obtain ⟨ha,hb,hc⟩ := h J.n _ (allowed J hy)
  refine ⟨ha,hb,?_⟩
  intro u v hne
  obtain ⟨A,hm,hs,hl⟩ := hc u v hne
  refine ⟨A,hm,hs,?_⟩
  intro S ht
  rw [← capacities,← capacities]
  exact hl S ht
end Library
end ConstrainedForest.PT

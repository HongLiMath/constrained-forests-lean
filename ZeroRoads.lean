import ZeroKruskal
/-! Lift every zero-price Kruskal edge to its actual strip road.
Together these cost at most zero in the chart. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Space
open BSet Kruskal
variable {I : Instance} (S : I.Space) (C : I.Chart)
def freeMerges := (run S.P C.d).filter (fun q => decide (q.p ≤ 0))
def freeRoads := I.unionEdges (S.freeMerges C) (fun q => C.road q.a q.b)
variable {S C} {F R : I.Edges} {X : I.Cut}
namespace Sound
variable (h : S.Sound C F)
include h
theorem free_sub : sub (S.freeRoads C) S.M := by
  intro e he
  obtain ⟨q,hq,hr⟩ := I.union_mem.mp he
  have ht := (run_spec S.P C.d).valid _ (List.mem_filter.mp hq).1
  exact h.support (h.included _ ht.left) (h.included _ ht.right) _ hr

theorem free_zero : I.cost (S.freeRoads C) ≤ 0 := by
  apply Rat.le_trans (I.union_cost _ _)
  rw [← rs_zero (S.freeMerges C)]
  apply rs_mono
  intro q hq
  obtain ⟨hm,h0⟩ := List.mem_filter.mp hq
  have ht := (run_spec S.P C.d).valid _ hm
  have hs := h.length (h.included _ ht.left) (h.included _ ht.right)
  rw [← ht.fee] at hs
  exact Rat.le_trans hs (of_decide_eq_true h0)

theorem free_misses (hf : sub F R) (hs : sub (S.freeRoads C) R) (hx : I.misses R X) :
    ∀ q ∈ run S.P C.d, q.p ≤ 0 → X q.a = X q.b := by
  intro q hq he
  have ht := (run_spec S.P C.d).valid _ hq
  have hm : q ∈ S.freeMerges C := List.mem_filter.mpr ⟨hq,decide_eq_true he⟩
  have hr : sub (C.road q.a q.b) R :=
    sub_trans (I.union_contains (F:=fun r : Merge I.n => C.road r.a r.b) hm) hs
  exact (I.links_iff _ _ _).mp
    (I.links_sub (sub_cup hf hr) (h.path (h.included _ ht.left) (h.included _ ht.right))) X hx
end Sound
end ConstrainedForest.Instance.Space

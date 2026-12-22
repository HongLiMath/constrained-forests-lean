import RealLinks
/-! Realize a link list by roads in the final chart together with
previous purchases and the zero-price part of the Kruskal tree. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet Kruskal Off TrailSystem
namespace Space
variable {I : Instance} (S : I.Space) (s : I.Shopping) (M : Engine I)
    (xs : List (Link I))
def selectedRoads (s : I.Shopping) (M : Engine I) (xs : List (Link I)) :=
  I.unionEdges xs (fun i => s.C.road ((ends M).left i) ((ends M).right i))
def roadForest := cup s.F (cup (S.freeRoads s.C) (selectedRoads s M xs))

variable {S s M xs} {H : I.TrailSystem} {X : I.Cut}
namespace Paid
variable (h : S.Paid s) (he : H.P = S.P) (hr : H.realizable s.C.d M xs)
include h he hr
theorem forest_allowed : sub (S.roadForest s M xs) S.M := by
  apply sub_cup h.allowed
  apply sub_cup h.valid.free_sub
  intro e hm
  obtain ⟨i,hi,hu⟩ := I.union_mem.mp hm
  have hl := (hr i hi).left
  have hh := (hr i hi).right
  rw [he] at hl hh
  exact h.valid.support (h.valid.included _ hl) (h.valid.included _ hh) _ hu

theorem roads_cost : I.cost (selectedRoads s M xs) ≤ rs xs (Link.length H s.C.d) := by
  apply Rat.le_trans (I.union_cost _ _)
  apply rs_mono
  intro i hi
  have hl := (hr i hi).left
  have hh := (hr i hi).right
  rw [he] at hl hh
  exact Rat.le_trans (h.valid.length (h.valid.included _ hl) (h.valid.included _ hh))
    (hr i hi).price

theorem forest_cost : I.cost (S.roadForest s M xs) ≤ s.pre + rs xs (Link.length H s.C.d) := by
  apply Rat.le_trans (I.cost_union _ _)
  apply price_add h.billed
  apply Rat.le_trans (I.cost_union _ _)
  have ht := price_add h.valid.free_zero (h.roads_cost he hr)
  rw [Rat.zero_add] at ht
  exact ht

theorem forest_cut (hx : I.misses (S.roadForest s M xs) X) :
    Uncut xs X ∧ FlatTips (I:=I) (H.coarseBott s.C.d) H.P X := by
  have hp : sub s.F (S.roadForest s M xs) := inl_sub _ _
  constructor
  · intro i hi
    have hl := (hr i hi).left
    have hh := (hr i hi).right
    rw [he] at hl hh
    rw [(hr i hi).source,(hr i hi).target]
    have h1 : sub (selectedRoads s M xs) (S.roadForest s M xs) :=
      sub_trans (inr_sub _ _) (inr_sub _ _)
    have h2 := I.union_contains
      (F:=fun j => s.C.road ((ends M).left j) ((ends M).right j)) hi
    have hu := h.valid.path (h.valid.included _ hl) (h.valid.included _ hh)
    exact (I.links_iff _ _ _).mp (I.links_sub (sub_cup hp (sub_trans h2 h1)) hu) X hx
  · apply flat_coarse
    rw [he]
    exact h.valid.free_misses hp (sub_trans (inl_sub _ _) (inr_sub _ _)) hx

end Paid
end Space
end ConstrainedForest.Instance

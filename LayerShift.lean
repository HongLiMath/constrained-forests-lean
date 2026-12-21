import LayerBoundary
/-! Fix one shift for the entire extension, not one per edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Anchors
open Planar Kruskal Layers
variable {α : Type} {n : Nat} (A : Anchors α n)

def breakCost (b : Rat) (e : Leg α) :=
  if A.r e.x ≤ A.r e.y then crossFee (A.r e.x) (A.r e.y) b
  else crossFee (A.r e.y) (A.r e.x) b
def breakCoords (e : Leg α) :=
  endpoints (A.r e.x) (A.r e.y) ++ endpoints (A.r e.y) (A.r e.x)

theorem charge_nn (b : Rat) (e : Leg α) : 0 ≤ A.breakCost b e := by
  rw [breakCost]; split <;> apply cross_nn <;> exact A.nn _
theorem charge_mean {e : Leg α} {ds : Mesh} (he : e ∈ A.G)
    (hm : Part 1 2 (A.G.flatMap A.breakCoords) ds) :
    area ds (fun b => A.breakCost b e) ≤ 6*e.len := by
  have hw := fun z (h : z ∈ A.breakCoords e) =>
    (show z ∈ A.G.flatMap A.breakCoords from List.mem_flatMap.mpr ⟨e,he,h⟩)
  by_cases hh : A.r e.x ≤ A.r e.y
  · simp only [breakCost,if_pos hh]
    exact cross_mean hm (fun _ h => hw _ (List.mem_append_left _ h)) (A.nn _) hh (A.shift he).2
  · simp only [breakCost,if_neg hh]
    exact cross_mean hm (fun _ h => hw _ (List.mem_append_right _ h)) (A.nn _)
      (Rat.le_of_lt (Rat.not_le.mp hh)) (A.shift he).1

theorem good_shift : ∃ b : Rat, 1 < b ∧ b < 2 ∧ rs A.G (A.breakCost b) ≤ 6*span A.G := by
  have hl : (1:Rat) < 2 := by decide +kernel
  have hm := mesh_spec (Rat.le_of_lt hl) (A.G.flatMap A.breakCoords)
  let f := fun b => rs A.G (A.breakCost b)
  obtain ⟨⟨r,hr,he⟩,ht⟩ := hm.min_sample hl f
  have hv := (hm.valid _ hr).2
  rw [he] at hv
  rw [show (2:Rat)-1=1 by decide +kernel,Rat.one_mul] at ht
  refine ⟨_,hv.1,hv.2,Rat.le_trans ht ?_⟩
  unfold f span
  rw [area_rs,← rs_smul]
  exact rs_mono (fun _ h => A.charge_mean h hm)

variable {b : Rat} {e : Leg α}
theorem separated_charge (hb : 1 ≤ b) (hc : b < 2)
    (hd : layer b (A.r e.x) ≠ layer b (A.r e.y)) :
    A.r e.x+A.r e.y ≤ 2*A.breakCost b e := by
  rw [breakCost]; split
  next he =>
    have := separated_fee hb hc (A.nn _) he hd
    grind
  next he =>
    have := separated_fee hb hc (A.nn _) (Rat.le_of_lt (Rat.not_le.mp he)) (Ne.symm hd)
    grind
end ConstrainedForest.Anchors

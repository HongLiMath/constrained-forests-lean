import Identify
/-! Retaining physical witnesses when two prepaid terminals are identified. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open Kruskal BSet
variable {I : Instance}
def Chart.identify (C : I.Chart) (a b : I.Vertex) : I.Chart :=
  ⟨tab fun x => tab (collapsed C.d a b x),
   tab fun x => tab fun y =>
     if C.d x y ≤ viaHub C.d a b x y then C.road x y
     else cup (C.road x (closer C.d a b x)) (C.road y (closer C.d a b y))⟩
@[simp] theorem Chart.identify_d (C : I.Chart) (a b : I.Vertex) :
    (C.identify a b).d = collapsed C.d a b := by simp [identify]

def Chart.uses (C : I.Chart) (a b x y : I.Vertex) :=
  cup (C.road x (closer C.d a b x)) (C.road y (closer C.d a b y))

theorem Chart.identify_road (C : I.Chart) (a b x y : I.Vertex) :
    (C.identify a b).road x y =
      if C.d x y ≤ viaHub C.d a b x y then C.road x y else C.uses a b x y := by
  simp [identify,uses]

namespace Space
inductive Built (S : I.Space) : I.Chart → Prop where
  | init : Built S S.original
  | step {C a b} (h : Built S C) (ha : S.P a = true) (hb : S.P b = true) :
      Built S (C.identify a b)
namespace Sound
variable {S : I.Space} {C : I.Chart} {F : I.Edges} {a b : I.Vertex} (h : S.Sound C F)
  (ha : S.V a = true) (hb : S.V b = true)
include h ha hb
theorem through (hf : I.Links F a b) {x y : I.Vertex} (hx : S.V x = true) (hy : S.V y = true) :
    I.Links (cup F (C.uses a b x y)) x y := by
  have hl : I.Links F (closer C.d a b x) (closer C.d a b y) := by
    rcases closer_either C.d a b x with he | he <;>
      rcases closer_either C.d a b y with hg | hg <;> rw [he,hg]
    · exact I.links_refl _ _
    · exact hf
    · exact I.links_symm hf
    · exact I.links_refl _ _
  have h1 := h.path hx (closer_mem C.d a b ha hb x)
  have h2 := h.path hy (closer_mem C.d a b ha hb y)
  have h3 : sub F (cup F (C.uses a b x y)) := inl_sub _ _
  apply I.links_trans (I.links_sub (sub_cup h3 (sub_trans (inl_sub _ _) (inr_sub _ _))) h1)
  exact I.links_trans (I.links_sub h3 hl)
    (I.links_symm (I.links_sub (sub_cup h3 (sub_trans (inr_sub _ _) (inr_sub _ _))) h2))

theorem identify (hf : I.Links F a b) : S.Sound (C.identify a b) F := by
  have hn := collapsed_nn C.d a b h.nonneg ha hb
  refine ⟨h.toOk,by rw [Chart.identify_d]; exact hn,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Chart.identify_d]
    intro x hx
    exact Rat.le_antisymm (Rat.le_trans (reduced _ _ _ _ _) (show C.d x x ≤ 0 by rw [h.diag _ hx]; exact Rat.le_refl))
      (hn x x hx hx)
  · rw [Chart.identify_d]
    intro x y hx hy
    unfold collapsed viaHub
    rw [h.symm hx hy,Rat.add_comm]
  · rw [Chart.identify_d]
    intro x y z hx hy hz
    apply triangle_hub (toPair_nonneg _ _ _ h.nonneg ha hb hy) (h.triangle hx hy hz)
      (toPair_tri C.d a b h.triangle ha hb hx hy)
    rw [h.symm hy hz]
    exact toPair_tri C.d a b h.triangle ha hb hz hy
  · rw [Chart.identify_d]
    exact fun hx hy => Rat.le_trans (reduced _ _ _ _ _) (h.physical hx hy)
  · intro x y hx hy
    rw [Chart.identify_road]
    split
    · exact h.support hx hy
    · exact sub_cup (h.support hx (closer_mem C.d a b ha hb _))
        (h.support hy (closer_mem C.d a b ha hb _))
  · intro x y hx hy
    rw [Chart.identify_road,Chart.identify_d,collapsed,least]
    split
    · exact h.length hx hy
    · have h1 := h.length hx (closer_mem C.d a b ha hb x)
      have h2 := h.length hy (closer_mem C.d a b ha hb y)
      exact Rat.le_trans (I.cost_union _ _)
        (Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2))
  · intro x y hx hy
    rw [Chart.identify_road]
    split
    · exact h.path hx hy
    · exact h.through ha hb hf hx hy
end Sound
end Space
end ConstrainedForest.Instance

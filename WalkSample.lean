import Tape
/-! Prices of points along the path are bounded by the two lengths
obtained by cutting its ordered list at that occurrence. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {I : Instance} (d : Table I.n)
def atLeg (i : Leg I.Vertex) (t : Rat) :=
  OnInterval (d i.x) (d i.y) i.len t

variable {d} {H : I.TrailSystem} {y : I.Point}
    {i : Leg I.Vertex} {xs ys : List (Leg I.Vertex)} {x z : I.Vertex}
    {p : Trail I} {k : Key I} {t : Rat}

structure OnTape (H : I.TrailSystem) (p : Trail I) (i : Leg I.Vertex) (r : Rat) : Prop where
  split : ∃ as bs, H.tape p = as ++ i::bs ∧ r = span as

namespace Placed
variable (h : H.Placed d y)
include h
theorem walk_bound (hx : H.K x = true) (hw : Walk (H.Ground d) x xs z) :
    H.K z = true ∧ d x z ≤ span xs := by
  induction hw with
  | nil => rw [span_nil,h.diag _ hx]; exact ⟨hx,Rat.le_refl⟩
  | @cons i xs z hi _ ih =>
    obtain ⟨hz,he⟩ := ih hi.right
    exact ⟨hz,Rat.le_trans (h.tri hx hi.right hz) (price_add hi.bounded he)⟩

theorem arms_at (hp : p ∈ H.G) (hk : label (I:=I) p = some k)
    (hc : H.candidate d p = true) (he : H.tape p = xs ++ i::ys)
    (ht : 0 ≤ t) (hu : t ≤ i.len) :
    let l := span xs + t
    let r := H.pathCost p - l
    let A : Spot I.n := ⟨k.1,k.2,l,r,atLeg (I:=I) d i t⟩
    A.Short H.P d := by
  have hpos := of_decide_eq_true hc
  have hkey := h.key_terms (mem_keys.mpr ⟨_,hp,hpos.1,hk⟩)
  obtain ⟨hl,hi,hr⟩ := (h.walk hp hk).through he
  have ha := h.contained _ hkey.1
  have hx := (h.walk_bound ha hl).2
  rw [h.sym ha hi.left] at hx
  have hy := (h.walk_bound hi.right hr).2
  have hq := key_label (H:=H) (d:=d) hk
  have hpr : Profile H.P d (atLeg (I:=I) d i t) :=
    (h.profile hi.left).interval (h.profile hi.right) ht hu
      (fun a h' => h.move hi.left hi.right hi.bounded a (h.contained _ h'))
  refine ⟨hpr,⟨hkey.1,hkey.2,?_,?_⟩,by change 0 < H.fee d k; rw [← hq]; exact hpos.1,?_⟩
  · apply Rat.le_trans (least_left _ _)
    change t + d i.x k.1 ≤ span xs+t
    rw [Rat.add_comm t]
    exact Rat.add_le_add_right.mpr hx
  · apply Rat.le_trans (least_right _ _)
    change i.len - t + d i.y k.2 ≤ H.pathCost p - (span xs + t)
    rw [← h.length hp,he,span_append,span_cons]
    rw [show span xs + (i.len+span ys) - (span xs+t) = i.len-t+span ys by grind]
    exact Rat.add_le_add_left.mpr hy
  · change (span xs+t+(H.pathCost p-(span xs+t))) - H.fee d k ≤ gammaCF*H.fee d k
    rw [← hq,show span xs+t+(H.pathCost p-(span xs+t)) = H.pathCost p by grind]
    exact hpos.2

theorem walk_sample {r : Rat} (hp : p ∈ H.G) (hk : label (I:=I) p = some k)
    (hc : H.candidate d p = true) (ho : H.OnTape p i r) (ht : 0 ≤ t) (hu : t ≤ i.len) :
    let A : Spot I.n := ⟨k.1,k.2,r+t,H.pathCost p-(r+t),atLeg (I:=I) d i t⟩
    A.Short H.P d := by
  obtain ⟨xs,ys,he,rfl⟩ := ho.split
  exact h.arms_at hp hk hc he ht hu
end Placed
end ConstrainedForest.Instance.TrailSystem

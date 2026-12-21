import WalkSample
import IntervalDepth
/-! A point, at a vertex or on a copy, gives a distance vector
on the retained vertices. It satisfies both triangle inequalities. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
theorem along_upper {a b x y L c : Rat} (t : Rat)
    (ha : a ≤ x+c) (hb : b ≤ y+c) : along L t a b ≤ along L t x y + c := by
  rw [Rat.add_comm _ c]
  apply least_move <;> grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
structure Location (f : I.Vertex → Rat) : Prop where
  profile : Profile H.P d f
  nn : ∀ a, H.K a = true → 0 ≤ f a
  contact : ∀ a, H.K a = true → Close H.K f (d a) (f a)

variable {H d} {y : I.Point} {x : I.Vertex} {i : Leg I.Vertex} {t : Rat}
namespace Placed
variable (h : H.Placed d y)
include h
theorem at_vertex (hx : H.K x = true) : H.Location d (d x) :=
  ⟨h.profile hx,fun _ ha => h.nn _ _ hx ha,fun _ ha => h.move hx ha Rat.le_refl⟩
theorem step_close (hi : H.Ground d i) : Close H.K (d i.x) (d i.y) i.len :=
  h.move hi.left hi.right hi.bounded

theorem location (hi : H.Ground d i) (ht : 0 ≤ t) (hu : t ≤ i.len) :
    H.Location d (atLeg (I:=I) d i t) := by
  have hc := h.step_close hi
  have hl := h.at_vertex hi.left
  have hr := h.at_vertex hi.right
  refine ⟨hl.profile.interval hr.profile ht hu (hc.restrict h.contained),?_,?_⟩
  · intro a ha
    have h1 := hl.nn _ ha
    have h2 := hr.nn _ ha
    apply least_bound <;> grind
  · intro a ha b hb
    have hx := hl.contact _ ha _ hb
    have hy := hr.contact _ ha _ hb
    exact ⟨along_upper _ hx.1 hy.1,along_bound ht hu hx.2 hy.2 (hc _ ha).1 (hc _ hb).1⟩

theorem from_left (hi : H.Ground d i) (ht : 0 ≤ t) :
    Close H.K (d i.x) (atLeg (I:=I) d i t) t := by
  intro a ha
  have hh := interval_diff (K:=H.K) (d i.x) (d i.y) i.len ht a ha
  rw [(h.step_close hi).interval_left _ ha,show t-0=t by grind] at hh
  exact hh

theorem to_right (hi : H.Ground d i) (hu : t ≤ i.len) :
    Close H.K (atLeg (I:=I) d i t) (d i.y) (i.len-t) := by
  intro a ha
  have hh := interval_diff (K:=H.K) (d i.x) (d i.y) i.len hu a ha
  rw [(h.step_close hi).interval_right _ ha] at hh
  exact hh
end Placed
end Instance.TrailSystem
end ConstrainedForest

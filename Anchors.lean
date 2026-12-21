import Stamp
/-! Fix the nearest designated site at each vertex, breaking ties in
favor of the vertex itself on the designated set. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Planar
variable {α : Type} {n : Nat}

structure Anchors (α : Type) (n : Nat) where
  P : Mask n
  u : Table n
  site : Fin n → α
  G : List (Leg α)
  f : α → Fin n → Rat
  m : α → Fin n
  metric : Pseudo P u
  stamp : Stamp P u site G f
  member : ∀ x, P (m x) = true
  fixed : ∀ a, P a = true → m (site a) = a
  best : ∀ x, depth P (f x) = f x (m x)

theorem Stamp.anchor {P : Mask n} {u : Table n} {G : List (Leg α)}
    {site : Fin n → α} {f : α → Fin n → Rat}
    (h : Stamp P u site G f) (hp : ∃ a, P a = true) (hi : ∀ a b, site a = site b → a=b) :
    ∃ m : α → Fin n, (∀ x, P (m x) = true) ∧ (∀ a, P a = true → m (site a) = a) ∧
      ∀ x, depth P (f x) = f x (m x) := by
  classical
  have hs : ∀ x, ∃ a, P a = true ∧ depth P (f x) = f x a ∧
      (∀ b, P b = true → x = site b → a=b) := by
    intro x
    by_cases he : ∃ a, P a = true ∧ x = site a
    · obtain ⟨a,ha,rfl⟩ := he
      obtain ⟨b,hb,hb',_⟩ := nearest hp (f (site a))
      refine ⟨a,ha,Rat.le_antisymm (depth_le _ ha) ?_,fun _ _ hx => hi _ _ hx⟩
      rw [h.zero _ ha,hb']; exact h.nn _ _ hb
    obtain ⟨a,ha,ha',_⟩ := nearest hp (f x)
    exact ⟨a,ha,ha',fun b hb hx => False.elim (he ⟨b,hb,hx⟩)⟩
  let m := fun x => Classical.choose (hs x)
  have ht := fun x => Classical.choose_spec (hs x)
  exact ⟨m,fun x => (ht x).1,fun a ha => (ht (site a)).2.2 a ha rfl,fun x => (ht x).2.1⟩

namespace Anchors
variable (A : Anchors α n) {e : Leg α}
def r (x : α) := depth A.P (A.f x)
def cost (F : α → Fin n) (e : Leg α) := A.u (F e.x) (F e.y)
def Eligible (F : α → Fin n) :=
  ∀ x, A.P (F x) = true ∧ A.u (A.m x) (F x) ≤ 40006*A.r x
def Valid (F : α → Fin n) := A.Eligible F ∧ ∀ a, A.P a = true → F (A.site a) = a

theorem nn (x : α) : 0 ≤ A.r x := by rw [r,A.best]; exact A.stamp.nn _ _ (A.member x)
theorem zero {a : Fin n} (ha : A.P a = true) : A.r (A.site a) = 0 := by
  rw [r,A.best,A.fixed _ ha,A.stamp.zero _ ha]
theorem initial_valid : A.Valid A.m := by
  refine ⟨fun x => ⟨A.member x,?_⟩,A.fixed⟩
  rw [A.metric.diag _ (A.member x)]
  exact Rat.mul_nonneg (by decide +kernel) (A.nn x)

theorem shift (he : e ∈ A.G) :
    A.r e.x ≤ e.len + A.r e.y ∧ A.r e.y ≤ e.len + A.r e.x :=
  ⟨(A.stamp.step e he).shift ⟨_,A.member e.x⟩,
    (A.stamp.step e he).symm.shift ⟨_,A.member e.y⟩⟩
theorem length_nn (he : e ∈ A.G) : 0 ≤ e.len := by
  have := A.shift he; grind
theorem middle (he : e ∈ A.G) :
    A.u (A.m e.x) (A.m e.y) ≤ A.r e.x+(e.len+A.r e.y) := by
  have ht := A.stamp.tri e.x (A.member e.x) (A.member e.y)
  rw [r,r,A.best,A.best]
  exact Rat.le_trans ht (Rat.add_le_add_left.mpr ((A.stamp.step e he _ (A.member e.y)).1))

theorem coarse_cost (he : e ∈ A.G) {F : α → Fin n} (hf : A.Eligible F) :
    A.cost F e ≤ 40007*(A.r e.x+A.r e.y)+e.len := by
  have ha := A.metric.tri (hf e.x).1 (A.member e.x) (hf e.y).1
  have hb := A.metric.tri (A.member e.x) (A.member e.y) (hf e.y).1
  rw [A.metric.symm (hf e.x).1 (A.member e.x)] at ha
  have := A.middle he
  have := (hf e.x).2
  have := (hf e.y).2
  unfold cost
  grind
end Anchors
end ConstrainedForest

import StarCenter
/-! Geometry in the settled metric, including the two arm lengths
of a trail split at a point that is not a graph vertex. -/
set_option autoImplicit false
namespace ConstrainedForest
namespace Instance.Space.Sound
open Kruskal
variable {I : Instance} {S : I.Space} {F : I.Edges} {C : I.Chart}
    (h : S.Sound C F) (he : S.Settled C)
include h
theorem move {x y : I.Vertex} (hx : S.V x = true) (hy : S.V y = true)
    {l : Rat} (hl : C.d x y ≤ l) : Close S.P (C.d x) (C.d y) l := by
  intro a ha
  have h0 := h.included a ha
  have hg : C.d y x ≤ l := by rw [h.symm hy hx]; exact hl
  exact ⟨Rat.le_trans (h.triangle hx hy h0) (Rat.add_le_add_right.mpr hl),
    Rat.le_trans (h.triangle hy hx h0) (Rat.add_le_add_right.mpr hg)⟩

theorem edge_bound {e : Fin I.m} (hm : S.M e = true)
    (hx : S.V (I.left e) = true) (hy : S.V (I.right e) = true) :
    C.d (I.left e) (I.right e) ≤ I.price e := by
  apply Rat.le_trans (h.physical hx hy)
  rw [S.original_d]
  exact I.dist_edge (fun e _ => I.nonneg e) hm

include he
theorem profile {x : I.Vertex} (hx : S.V x = true) : Profile S.P C.d (C.d x) := by
  refine ⟨fun a ha => h.nonneg _ _ hx (h.included a ha),?_,?_⟩
  · intro a b ha hb
    rw [h.symm hx (h.included _ ha)]
    exact h.triangle (h.included _ ha) hx (h.included _ hb)
  · intro a b c ha hb hc
    exact he ⟨x,a,b,c⟩ ⟨hx,ha,hb,hc⟩

theorem edge_profile {e : Fin I.m} (hm : S.M e = true)
    (hx : S.V (I.left e) = true) (hy : S.V (I.right e) = true)
    {t : Rat} (ht : 0 ≤ t) (hu : t ≤ I.price e) :
    Profile S.P C.d (OnInterval (C.d (I.left e)) (C.d (I.right e)) (I.price e) t) :=
  (h.profile he hx).interval (h.profile he hy) ht hu (h.move hx hy (h.edge_bound hm hx hy))
end Instance.Space.Sound

namespace Kruskal
variable {n : Nat} {P : BSet (Fin n)} {d : Table n}
structure Arms (P : BSet (Fin n)) (f : Fin n → Rat) (a b : Fin n) (l r : Rat) : Prop where
  left : P a = true
  right : P b = true
  fromLeft : f a ≤ l
  fromRight : f b ≤ r

namespace Arms
variable {a b : Fin n} {f : Fin n → Rat} {l r : Rat} (h : Arms P f a b l r)
include h
theorem minimum : depth P f ≤ least l r :=
  least_bound (Rat.le_trans (depth_le f h.left) h.fromLeft)
    (Rat.le_trans (depth_le f h.right) h.fromRight)
theorem longer (hn : Nonneg P d) (hf : Profile P d f) :
    bott P d a b ≤ l + depth P f ∨ bott P d a b ≤ r + depth P f := by
  obtain ⟨x,hx,he,_⟩ := nearest ⟨a,h.left⟩ f
  rw [he]
  rcases (ultrametric hn).fork h.left h.right hx with h1 | h2
  · exact .inl (Rat.le_trans h1 (Rat.le_trans (bott_le hn h.left hx)
      (Rat.le_trans (hf.path h.left hx) (Rat.add_le_add_right.mpr h.fromLeft))))
  · exact .inr (Rat.le_trans h2 (Rat.le_trans (bott_le hn h.right hx)
      (Rat.le_trans (hf.path h.right hx) (Rat.add_le_add_right.mpr h.fromRight))))

theorem shorter (hn : Nonneg P d) (hf : Profile P d f) :
    least l r ≤ depth P f + (l+r-bott P d a b) := by
  have := h.longer hn hf
  have := least_left l r
  have := least_right l r
  grind

theorem path (hn : Nonneg P d) (hf : Profile P d f) : bott P d a b ≤ l+r :=
  Rat.le_trans (bott_le hn h.left h.right)
    (Rat.le_trans (hf.path h.left h.right) (price_add h.fromLeft h.fromRight))

theorem price_near_left : f a + depth P f ≤ l+r := price_add h.fromLeft
  (Rat.le_trans (depth_le f h.right) h.fromRight)
theorem price_near_right : f b + depth P f ≤ l+r := by
  rw [Rat.add_comm (f b)]
  exact price_add (Rat.le_trans (depth_le f h.left) h.fromLeft) h.fromRight
end Arms
end Kruskal
end ConstrainedForest

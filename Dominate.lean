import PriceCone
/-! An explicit family of terminal distance certificates. This implies
domination for all walks, regardless of direction or repeated edges. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding
variable {α : Type} {n : Nat}
def Lips (xs : List (Leg α)) (F : α → Rat) :=
  ∀ e ∈ xs, gap (F e.x) (F e.y) ≤ e.len
def Dominates (P : BSet (Fin n)) (d : Table n) (site : Fin n → α) (xs : List (Leg α)) :=
  ∀ a, P a = true → ∃ F : α → Rat, (∀ b, P b = true → F (site b) = d a b) ∧ Lips xs F

theorem Lips.reverse_gap {xs : List (Leg α)} {F : α → Rat} (h : Lips xs F)
    {e : Leg α} (he : e ∈ xs ∨ (⟨e.y,e.x,e.len⟩ : Leg α) ∈ xs) :
    gap (F e.x) (F e.y) ≤ e.len := by
  rcases he with he|he
  · exact h _ he
  · rw [gap_comm]; exact h _ he
theorem Lips.walk {xs : List (Leg α)} {F : α → Rat} (h : Lips xs F) {a b : α}
    {ys : List (Leg α)} (hw : Walk (fun e => e ∈ xs ∨ (⟨e.y,e.x,e.len⟩ : Leg α) ∈ xs) a ys b) :
    gap (F a) (F b) ≤ span ys := by
  induction hw with
  | nil => rw [gap_diag]; exact Rat.le_refl
  | cons he _ ih => exact gap_chain (h.reverse_gap he) ih

theorem Lips.inflated {F : α → Rat} {xs : List (Leg α)} {k : Rat}
    (h : ∀ s ∈ xs, gap (F s.x) (F s.y) ≤ k*s.len) : Lips (inflate k xs) F := by
  intro e he
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
  exact h s hs

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {a b : I.Vertex}
    {x : Pin I} {s : LineSeg I} {y : I.Point}
namespace Placed
variable (h : H.Placed d y)
include h

theorem cone_terminal (ha : H.P a = true) (hb : H.P b = true) :
    H.cone d a (.site b) = H.weightedDist d a b := by
  have hk := h.contained _ hb
  have hz : H.radius d (.site b) = 0 := h.zero_terminal hb
  have he : H.radius d (.site b) = Pin.dist d (.site b) b := hz.trans (h.diag _ hk).symm
  rw [h.cone_eq (x:=.site b) ha hb (h.profile hk) he,coneVia,hz,tollValue,(grid_prices H d).stack_zero]
  unfold weightedDist
  rw [h.sym (h.contained _ ha) hk]
  rfl

theorem cone_segment (ha : H.P a = true) (he : H.Straight d s) :
    gap (H.cone d a s.x) (H.cone d a s.y) ≤ H.pieceFee d s := by
  obtain ⟨b,hb,hl,hr⟩ := he.witness
  rw [h.cone_eq ha hb he.left hl,h.cone_eq ha hb he.right hr]
  apply (grid_prices H d).along_price
  rw [he.exactLen]
  exact gap_shift (he.step _ ha)

theorem cone_port (ha : H.P a = true) (he : H.Fair d s) (hb : H.P b = true)
    (hy : s.y = .site b) (hl : s.len = s.x.dist d b) :
    gap (H.cone d a s.x) (H.cone d a s.y) ≤ densityCap*s.len := by
  obtain ⟨hc,hc'⟩ := nearFor_spec ha d s.x
  have hz : H.radius d s.y = 0 := by rw [hy]; exact h.zero_terminal hb
  have hy' : H.radius d s.y = s.y.dist d b := by
    rw [hz,hy]; exact (h.diag _ (h.contained _ hb)).symm
  have ht : H.radius d s.x ≤ s.len := by rw [hl]; exact depth_le _ hb
  have hd := Rat.le_trans (h.coarse_bounded hc hb)
    (Rat.mul_le_mul_of_nonneg_left (he.left.path hc hb) (by decide +kernel))
  rw [← hc',← hl] at hd
  have hm : H.coarseBott d (H.nearFor d a s.x) b ≤ 4*s.len :=
    (show ∀ u v w : Rat, u ≤ 2*(v+w) → v ≤ w → u ≤ 4*w by intros; grind) _ _ _ hd ht
  rw [h.cone_eq ha hc he.left hc',h.cone_eq ha hb he.right hy',coneVia,coneVia,hz]
  exact (grid_prices H d).port_price (gap_shift (he.step _ ha)) he.nn ht
    (fun p _ => ((H.coarse_ultra d h.nonneg).threshold ha hc hb p).imp_left
      (fun hp => Rat.le_trans hp hm))

theorem cone_outside (ha : H.P a = true) :
    Lips (H.G.flatMap (H.outside d)) (H.cone d a) := by
  intro e he
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
  unfold outside at he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  have hs : z.seg ∈ H.parts d p := List.mem_map.mpr ⟨z,(List.mem_filter.mp hz).1,rfl⟩
  change gap _ _ ≤ H.pieceFee d z.seg
  exact h.cone_segment (s:=z.seg) ha (h.part_straight hp hs)

theorem cone_hooks (ha : H.P a = true) :
    Lips (inflate densityCap ((H.groups d).flatMap (H.hooks d true))) (H.cone d a) := by
  apply Lips.inflated
  intro s hs
  obtain ⟨j,hj,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hf,b,hb,hy,hl⟩ := h.hook_spec hj hs
  change gap (H.cone d a s.x) (H.cone d a s.y) ≤ densityCap*s.len
  exact h.cone_port (s:=s) ha hf hb hy hl

theorem exterior_domination :
    Dominates H.P (H.weightedDist d) Pin.site (H.exterior d) := by
  intro v hv
  refine ⟨H.cone d v,fun _ hb => h.cone_terminal hv hb,?_⟩
  intro e he
  unfold exterior at he
  exact (List.mem_append.mp he).elim (h.cone_outside hv e) (h.cone_hooks hv e)
end Placed
end Instance.TrailSystem
end ConstrainedForest

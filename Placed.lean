import Incidence
/-! Metric information on the surviving physical vertices of the split.
The path metric is still taken in the whole strip. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open Off Kruskal BSet
namespace TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (y : I.Point)

structure Placed : Prop extends H.Priced d where
  trace : ∀ p ∈ H.G, Sequence (I.traverses H.K y) (marked H.P) p.src p.marks p.dst
  contained : sub H.P H.K
  nn : Nonneg H.K d
  diag : ∀ x, H.K x = true → d x x = 0
  sym : ∀ {x y}, H.K x = true → H.K y = true → d x y = d y x
  tri : ∀ {x y z}, H.K x = true → H.K y = true → H.K z = true → d x z ≤ d x y + d y z
  edge : ∀ {e}, I.internalEdges H.K y e = true → d (I.left e) (I.right e) ≤ I.price e
  profile : ∀ {x}, H.K x = true → Profile H.P d (d x)

namespace Placed
variable {H d y} (h : H.Placed d y) {x z : I.Vertex}
include h
theorem exists_term : ∃ a, H.P a = true := by
  obtain ⟨a,_,ha,_⟩ := h.pair
  exact ⟨a,ha⟩
theorem move {l : Rat} (hx : H.K x = true) (hz : H.K z = true) (hl : d x z ≤ l) :
    Close H.K (d x) (d z) l := by
  intro a ha
  have hg : d z x ≤ l := by rw [h.sym hz hx]; exact hl
  exact ⟨Rat.le_trans (h.tri hx hz ha) (Rat.add_le_add_right.mpr hl),
    Rat.le_trans (h.tri hz hx ha) (Rat.add_le_add_right.mpr hg)⟩

theorem passage {e : Fin I.m} (he : I.traverses H.K y (some x) e (some z)) :
    H.K x = true ∧ H.K z = true ∧ I.paid H.K e = I.price e ∧
    d x z ≤ I.paid H.K e := by
  obtain ⟨hx,hz,hm,hp,ha⟩ := I.traverses_inner he
  refine ⟨hx,hz,hp,?_⟩
  rw [hp]
  have hh := h.edge hm
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hh
  · rw [h.sym hx hz]; exact hh

theorem passage_close {e : Fin I.m} (he : I.traverses H.K y (some x) e (some z)) :
    Close H.K (d x) (d z) (I.paid H.K e) :=
  let q := h.passage he
  h.move q.1 q.2.1 q.2.2.2
theorem zero_terminal (hx : H.P x = true) : depth H.P (d x) = 0 :=
  Rat.le_antisymm (Rat.le_trans (depth_le _ hx) (show d x x ≤ 0 by rw [h.diag _ (h.contained _ hx)]; exact Rat.le_refl))
    (depth_pos (h.profile (h.contained _ hx)) h.exists_term)
end Placed
end TrailSystem

namespace Site.Focus
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : SplitOne}
    (h : w.Focus v b) (hm : I.MinPins w.y cut)
include h hm
theorem core_in_space : sub (w.core v cut) (w.space v).V := by
  intro x hx
  obtain ⟨a,_,ha,_⟩ := h.pair
  have hl : I.Links (I.internalEdges (w.core v cut) w.y) a x := by
    change I.keepAt (w.core v cut) w.y a x = true
    rwa [h.connected_core hm ha]
  exact w.space_iff.mpr ⟨a,ha,I.links_sub
    (I.internal_edges_sub (w.core_spec hm v).inside w.y) hl⟩

theorem placed (hs : Mader s) : (w.trails v cut s).Placed (w.nowD v) w.y := by
  have i := h.core_in_space hm
  have j := h.post_paid.valid
  refine ⟨h.priced hm hs,fun _ hp => I.record_chain h.toGood.normal ((w.trails_spec v cut hs).2.traces _ hp),
    (w.core_spec hm v).contains,fun _ _ hx hy => j.nonneg _ _ (i _ hx) (i _ hy),
    fun _ hx => j.diag _ (i _ hx),fun hx hy => j.symm (i _ hx) (i _ hy),
    fun hx hy hz => j.triangle (i _ hx) (i _ hy) (i _ hz),?_,fun hx => j.profile h.post_settled (i _ hx)⟩
  intro e he
  have ha := I.internal_edges_sub (w.core_spec hm v).inside w.y e he
  have hb := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp he).1
  exact j.edge_bound ha (i _ hb.1) (i _ hb.2)
end Site.Focus
end ConstrainedForest.Instance

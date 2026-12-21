import StripCut
/-! Tight components are monochromatic on the retained strips. This
also applies to every earlier growth partition. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

theorem BSet.cap_eq_of_sub {α : Type} {A B : BSet α} (h : sub A B) : cap B A = A := by
  apply BSet.ext
  intro v
  rw [cap,Bool.and_eq_true]
  exact ⟨And.right,fun hv => ⟨h v hv,hv⟩⟩

theorem Blocks.stable_cap {α : Type} (B : Blocks α) {S T : BSet α} (hs : B.stable S)
    (ht : B.stable T) : B.stable (cap S T) := by
  intro v w hv
  unfold cap
  rw [hs v w hv,ht v w hv]

namespace Instance.Site
variable {I : Instance} (w : I.Site)

theorem terminal_restricted : Proper.terminal w.G.f = w.P := by
  apply BSet.ext
  intro v
  change I.f (cap w.U (Proper.singleton v)) = true ↔ I.terminalsIn w.U v = true
  rw [I.trace_in]
  cases he : w.U v with
  | true =>
    have hv : sub (Proper.singleton v) w.U := point_sub he
    rw [cap_eq_of_sub hv]
    exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | false =>
    have hv : cap w.U (Proper.singleton v) = nil := by
      apply BSet.ext
      intro u
      simp only [cap,Bool.and_eq_true,nil,Proper.singleton,beq_iff_eq]
      grind
    simp [hv,I.proper.empty]

theorem sub_misses {F : I.Edges} (hs : sub F w.M) : w.G.misses F w.U := by
  intro e he
  have := hs e he
  simp [M,internalEdges,cap,inner] at this
  exact this.1.1.trans this.1.2.symm

theorem active_in {B : I.Partition} {v : I.Vertex} (ha : w.G.act B v = true) :
    ∃ u, w.P u = true ∧ B.rep u = v := by
  obtain ⟨u,hu,hp⟩ := w.G.proper.has_terminal ha
  rw [w.terminal_restricted] at hp
  exact ⟨u,hp,B.fiber_mem.mp hu⟩

namespace Good
variable {w : I.Site} (h : w.Good)
include h

theorem stable_U : w.finish.B.stable w.U :=
  (w.G.components_spec _ _).mpr (w.sub_misses h.growing.terminal_ok.1.restricted)

theorem residual_same {u v a : I.Vertex} (ha : w.U a = true) (hu : w.U u = true)
    (he : w.finish.B.cell u v = true) : w.res a u = w.res a v := by
  have hv := (h.stable_U u v he).symm.trans hu
  have ok := h.growing.terminal_ok.1
  have hz : w.res u v = 0 := w.G.dist_flat ok.nonneg ok.restricted ok.tight he
  have hs := h.symm hu hv
  have ht := h.tri ha hu hv
  have ht' := h.tri ha hv hu
  grind

theorem flat_coordinates {u v : I.Vertex} (he : w.finish.B.cell u v = true) :
    w.hor u = w.hor v ∧ w.ht u = w.ht v := by
  have hh := h.stable_U u v he
  unfold hor ht
  cases hu : w.U u with
  | false => rw [← hh,hu]; simp
  | true => rw [h.residual_same h.l_mem hu he,h.residual_same h.z_mem hu he,← hh,hu]; simp

theorem zones_coarser : w.finish.B.refines w.zones := by
  intro u v he
  apply w.zones_spec.mpr
  intro d _
  unfold high above
  rw [(h.flat_coordinates he).1]

theorem stable_kept : w.finish.B.stable w.kept := by
  intro u v he
  unfold kept diff roof above
  rw [h.stable_U u v he,(h.flat_coordinates he).2]

theorem stable_strip (v : I.Vertex) : w.finish.B.stable (w.strip v) :=
  w.finish.B.stable_cap h.stable_kept (w.finish.B.mono h.zones_coarser (w.zones.fiber_stable v))

theorem stable_zero {S : I.Cut} (hs : w.finish.B.stable S) (hu : sub S w.U) :
    I.f S = false := by
  have he : I.f (cap w.U S) = false :=
    (w.G.feasible_cuts _).mp h.growing.terminal_ok.2 S ((w.G.components_spec _ S).mp hs)
  rwa [cap_eq_of_sub hu] at he

theorem strip_zero (v : I.Vertex) : I.f (w.strip v) = false :=
  h.stable_zero (h.stable_strip v) (w.strip_sub v)

theorem trace_zero (v : I.Vertex) : I.f (I.terminalsIn (w.strip v)) = false :=
  (I.proper.trace _).trans (h.strip_zero v)

theorem earlier_stable (v : I.Vertex) {q : w.G.Event} (hq : q ∈ w.qs) :
    q.partition.stable (w.strip v) :=
  q.partition.mono (h.growing.event_props hq).2.2.2 (h.stable_strip v)

end Good
end Instance.Site
end ConstrainedForest

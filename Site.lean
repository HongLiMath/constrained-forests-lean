import Coarea
/-! A local problem keeps the original index sets. Only allowed edges in
the region can be traversed. The hub need not minimize the boundary bill. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

theorem restrict_components {U : I.Cut} (h : I.f U = false) (F : I.Edges) :
    (I.restricted U h).components F = I.components F :=
  I.need_components (fun S => I.f (cap U S)) (I.proper.restrict h) F

structure Site where
  y : I.Point
  R : I.Region
  zero : I.f R.U = false

namespace Site
variable {I : Instance} (w : I.Site)

abbrev U := w.R.U
abbrev a := w.R.a
abbrev G := I.restricted w.U w.zero
def M := I.internalEdges w.U w.y
def P := I.terminalsIn w.U
def vertices := (List.finRange I.n).filter w.P
def qs := (w.G.runGrowth w.M).1
def finish := (w.G.runGrowth w.M).2
def D := w.G.time w.qs
def Y := w.G.growth w.qs
def baseCost := 2*w.Y-2*w.D
def totalTime := w.G.totalLast w.finish.B w.qs
def res (u : I.Vertex) : I.Coord := w.G.dist w.M w.finish.d u
def bill (u : I.Vertex) := I.outsideSum w.U w.y (w.res u)
def ref := (argmin w.bill w.vertices).getD w.a
def residual := I.insideSum w.U w.y w.finish.d
def slack := w.residual-w.bill w.ref
def r := I.boundaryMass w.U w.y
def b₀ : I.Point := fun e => w.res w.ref (I.port w.U e)+w.G.idle w.qs (I.port w.U e)

theorem mem_vertices {u : I.Vertex} : u ∈ w.vertices ↔ w.P u = true := by
  simp [vertices,mem_all]

structure Good : Prop where
  normal : I.normal w.y
  large : 1 ≤ (I.N:Rat)*(gain*gain)
  covers : I.Covers w.y
  chosen : I.Chosen w.y thresholdCF w.R

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem nonneg : ∀ e, 0 ≤ w.y e := I.normal_nonneg h.normal

theorem connected {u v : I.Vertex} (hu : w.U u = true) (hv : w.U v = true) :
    w.G.Links w.M u v := by
  unfold Links
  rw [I.restrict_components]
  have hl : I.Links w.M w.a u := by change I.keepAt w.U w.y w.a u = true; rw [h.chosen.connected]; exact hu
  have hr : I.Links w.M w.a v := by change I.keepAt w.U w.y w.a v = true; rw [h.chosen.connected]; exact hv
  exact I.links_trans (I.links_symm hl) hr

theorem growing : w.G.Grows w.M w.G.initial w.qs w.finish :=
  w.G.growth_exists (I.restricted_connected h.chosen)

theorem nonneg_d : ∀ e, w.M e = true → 0 ≤ w.finish.d e := h.growing.terminal_ok.1.nonneg

theorem residual_pos (u v : I.Vertex) : 0 ≤ w.res u v :=
  w.G.dist_pos_or_zero h.nonneg_d _ _

theorem residual_zero (u : I.Vertex) : w.res u u = 0 := w.G.dist_self h.nonneg_d _

theorem ref_spec : w.P w.ref = true ∧ ∀ u, w.P u = true → w.bill w.ref ≤ w.bill u := by
  obtain ⟨v,hv⟩ := argmin_exists (w:=w.bill) ⟨w.a,w.mem_vertices.mpr h.chosen.hub⟩
  have hval : w.ref = v := by rw [ref,hv]; rfl
  rw [hval]
  obtain ⟨hmem,hm⟩ := argmin_spec hv
  exact ⟨w.mem_vertices.mp hmem,fun u hu => hm u (w.mem_vertices.mpr hu)⟩

theorem ref_mem : w.U w.ref = true := ((I.trace_in _ _).mp h.ref_spec.1).1

theorem residual_step {u : I.Vertex} (hu : w.U u = true)
    (e : Fin I.m) (he : w.M e = true) : I.variation (w.res u) e ≤ w.finish.d e := by
  have hl : w.U (I.left e) = true := by
    simp [M,internalEdges,cap,inner] at he
    exact he.1.1
  exact gap_le.mpr (w.G.dist_diff h.nonneg_d he (h.connected hu hl))

theorem bill_le {u : I.Vertex} (hu : w.P u = true) : w.bill u ≤ w.residual :=
  I.outside_control h.nonneg h.chosen.minimum (w.res u) (h.residual_pos u) hu
    (h.residual_zero _) (h.residual_step ((I.trace_in _ u).mp hu).1)

theorem slack_nonneg : 0 ≤ w.slack := by
  have hb := h.bill_le h.ref_spec.1
  unfold slack
  grind

theorem b₀_nonneg (e : Fin I.m) : 0 ≤ w.b₀ e := by
  have := h.residual_pos w.ref (I.port w.U e)
  have := (h.growing.idle_bounds (I.port w.U e)).1
  unfold b₀
  grind

theorem cut_lt : w.r < thresholdCF := by
  have hc := h.chosen.minimum.small
  rw [I.capY_boundary] at hc
  exact hc

theorem cut_nonneg : 0 ≤ w.r :=
  I.boundary_nonneg (fun _ _ => by decide +kernel) h.nonneg
end Good
end Site
end ConstrainedForest.Instance

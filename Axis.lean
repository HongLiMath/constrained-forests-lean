import Trials
/-! Diameter coordinates on the residual metric, extended by zero on
vertices outside the local problem. -/
set_option autoImplicit false
namespace ConstrainedForest

theorem twice_half (x : Rat) : 2*(x/2) = x := by
  rw [Rat.mul_comm,Rat.div_mul_cancel (by decide)]

namespace Instance.Site
open BSet
variable {I : Instance} (w : I.Site)

def pairs := w.vertices.flatMap (fun u => w.vertices.map (fun v => (u,v)))
def endpoints := (argmin (fun p => -w.res p.1 p.2) w.pairs).getD (w.a,w.a)
def l := w.endpoints.1
def z := w.endpoints.2
def diam := w.res w.l w.z
def dx (u v : I.Vertex) := if w.U v then w.res u v else 0
def hor : I.Coord := fun v => if w.U v then (w.res w.l v-w.res w.z v+w.diam)/2 else 0
def ht : I.Coord := fun v => if w.U v then (w.res w.l v+w.res w.z v-w.diam)/2 else 0
def rev : I.Coord := fun v => w.diam-w.hor v

theorem pair_mem (p : I.Vertex × I.Vertex) :
    p ∈ w.pairs ↔ w.P p.1 = true ∧ w.P p.2 = true := by
  obtain ⟨a,b⟩ := p
  simp [pairs,w.mem_vertices]

theorem axis_eq {v : I.Vertex} (hv : w.U v = true) :
    w.hor v+w.ht v = w.res w.l v ∧ w.rev v+w.ht v = w.res w.z v := by
  unfold rev hor ht
  rw [if_pos hv,if_pos hv]
  have := twice_half (w.res w.l v-w.res w.z v+w.diam)
  have := twice_half (w.res w.l v+w.res w.z v-w.diam)
  constructor <;> grind

theorem terminal_mem {v : I.Vertex} (hv : w.P v = true) : w.U v = true :=
  ((I.trace_in _ _).mp hv).1

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem symm {u v : I.Vertex} (hu : w.U u = true) (hv : w.U v = true) :
    w.res u v = w.res v u :=
  w.G.dist_sym h.nonneg_d (h.connected hu hv)
theorem tri {u v x : I.Vertex} (hu : w.U u = true) (hv : w.U v = true)
    (hx : w.U x = true) : w.res u x ≤ w.res u v + w.res v x :=
  w.G.dist_tri h.nonneg_d (h.connected hu hv) (h.connected hv hx)

theorem diameter_spec : w.P w.l = true ∧ w.P w.z = true ∧
    ∀ u v, w.P u = true → w.P v = true → w.res u v ≤ w.diam := by
  have ha : w.P w.a = true := h.chosen.hub
  obtain ⟨p,hp⟩ := argmin_exists (w:=fun p => -w.res p.1 p.2)
    ⟨(w.a,w.a),(w.pair_mem _).mpr ⟨ha,ha⟩⟩
  obtain ⟨hm,hbest⟩ := argmin_spec hp
  obtain ⟨hl,hz⟩ := (w.pair_mem p).mp hm
  have he : w.endpoints = p := by rw [endpoints,hp]; rfl
  unfold diam l z
  rw [he]
  refine ⟨hl,hz,?_⟩
  intro u v hu hv
  have hh : -w.res p.1 p.2 ≤ -w.res u v := hbest (u,v) ((w.pair_mem _).mpr ⟨hu,hv⟩)
  grind

theorem l_mem : w.U w.l = true := w.terminal_mem h.diameter_spec.1
theorem z_mem : w.U w.z = true := w.terminal_mem h.diameter_spec.2.1
theorem diam_nonneg : 0 ≤ w.diam := h.residual_pos _ _

theorem coordinate_bounds (v : I.Vertex) :
    0 ≤ w.hor v ∧ w.hor v ≤ w.diam ∧ 0 ≤ w.ht v ∧ 0 ≤ w.rev v ∧ w.rev v ≤ w.diam := by
  cases hv : w.U v with
  | false =>
    have := h.diam_nonneg
    simp [hor,ht,rev,hv]
    grind
  | true =>
    obtain ⟨hl,hr⟩ := w.axis_eq hv
    have h1 := h.tri h.l_mem hv h.z_mem
    rw [h.symm hv h.z_mem] at h1
    have h2 := h.tri h.l_mem h.z_mem hv
    have h3 := h.tri h.z_mem h.l_mem hv
    rw [h.symm h.z_mem h.l_mem] at h3
    unfold rev at hr ⊢
    unfold diam at hr ⊢
    grind

theorem terminal_height {v : I.Vertex} (hv : w.P v = true) :
    w.ht v ≤ w.hor v ∧ w.ht v ≤ w.rev v ∧ 2*w.ht v ≤ w.diam := by
  obtain ⟨hl,hz,hd⟩ := h.diameter_spec
  have := hd _ _ hl hv
  have := hd _ _ hz hv
  obtain ⟨ha,hb⟩ := w.axis_eq (w.terminal_mem hv)
  unfold rev at hb ⊢
  grind

theorem left_end : w.hor w.l = 0 ∧ w.ht w.l = 0 ∧ w.rev w.l = w.diam := by
  have := w.axis_eq h.l_mem
  have h0 := h.residual_zero w.l
  obtain ⟨hq,_,hh,_⟩ := h.coordinate_bounds w.l
  unfold rev at *
  grind

theorem right_end : w.hor w.z = w.diam ∧ w.ht w.z = 0 ∧ w.rev w.z = 0 := by
  have := w.axis_eq h.z_mem
  have h0 := h.residual_zero w.z
  obtain ⟨_,_,hh,hr,_⟩ := h.coordinate_bounds w.z
  unfold rev at *
  grind

theorem vary {e : Fin I.m} (he : w.M e = true) :
    I.variation w.hor e + I.variation w.ht e ≤ w.finish.d e := by
  have hu : w.U (I.left e) = true ∧ w.U (I.right e) = true := by
    simp [M,internalEdges,cap,inner] at he
    exact he.1
  obtain ⟨hl,hl'⟩ := w.axis_eq hu.1
  obtain ⟨hr,hr'⟩ := w.axis_eq hu.2
  have h1 := gap_le.mp (h.residual_step h.l_mem e he)
  have h2 := gap_le.mp (h.residual_step h.z_mem e he)
  unfold rev at hl' hr'
  unfold variation gap
  split <;> split <;> grind
end Good
end Instance.Site
end ConstrainedForest

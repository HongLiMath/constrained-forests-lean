import Phi
/-! The closed bands are disjoint on the copies themselves. Foreign
hits on a short trail are forced into its two small end intervals. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {j r : Key I} {f : I.Vertex → Rat}
    {x : I.Vertex} {i : Leg I.Vertex} {u t : Rat}

theorem OnTape.mem (ho : H.OnTape p i u) : i ∈ H.tape p := by
  obtain ⟨as,bs,he,_⟩ := ho.split
  rw [he]
  exact List.mem_append_right _ List.mem_cons_self

namespace Placed
variable (h : H.Placed d y)
include h
theorem by_foot (hj : j ∈ H.groups d) (hl : H.Location d f)
    (hd : H.sigma d j ≤ depth H.P f) (hr : 5*depth (H.footprint d j) f ≤ H.sigma d j) :
    H.Meets d j f := by
  obtain ⟨x,hx,hf,_⟩ := nearest (h.footprint_ne hj) f
  obtain ⟨A,hk,ha,he,p,hp,ho,hp'⟩ := h.foot_point hx
  have hx' := h.footprint_sub _ _ hx
  have hc := (hl.contact _ hx').restrict h.contained
  rw [← he] at hc
  rw [hf] at hr
  exact h.meet_build hj (mem_starts.mpr ⟨p,hp,(own_iff.mp ho).1,hp'⟩)
    (mem_cluster.mp hk).2 ha hc (hl.nn _ hx') hr hd

theorem vertex_meet (hj : j ∈ H.groups d) (hx : H.K x = true)
    (hb : H.sigma d j ≤ H.vertexPhi d j x) : H.Meets d j (d x) :=
  h.by_foot hj (h.at_vertex hx) (band_radius hb).1 (band_radius hb).2

theorem edge_meet (hj : j ∈ H.groups d) (hp : p ∈ H.G) (hi : H.OnTape p i u)
    (ht : 0 ≤ t) (hu : t ≤ i.len) (hb : H.sigma d j ≤ H.edgePhi d j p i t) :
    H.Meets d j (atLeg (I:=I) d i t) := by
  obtain ⟨hd,hr⟩ := band_radius hb
  by_cases ho : H.own d j p = true
  · obtain ⟨hc,k,hk,he⟩ := own_iff.mp ho
    have ha := h.walk_sample hp hk hc hi ht hu
    rw [nearDist,if_pos ho] at hr
    exact h.meet_build (A:=⟨k.1,k.2,u+t,H.pathCost p-(u+t),atLeg (I:=I) d i t⟩) hj (mem_starts.mpr ⟨p,hp,hc,hk⟩) he ha
      (Close.here _ _) Rat.le_refl hr hd
  · rw [nearDist,if_neg ho] at hr
    exact h.by_foot hj (h.location (h.ground hp _ hi.mem) ht hu) hd hr

theorem edge_unique (hj : j ∈ H.groups d) (hr : r ∈ H.groups d)
    (hp : p ∈ H.G) (hi : H.OnTape p i u) (ht : 0 ≤ t) (hu : t ≤ i.len)
    (hb : H.sigma d j ≤ H.edgePhi d j p i t) (hc : H.sigma d r ≤ H.edgePhi d r p i t) :
    j = r :=
  h.meet_unique hj hr (h.edge_meet hj hp hi ht hu hb) (h.edge_meet hr hp hi ht hu hc)

theorem vertex_unique (hj : j ∈ H.groups d) (hr : r ∈ H.groups d) (hx : H.K x = true)
    (hb : H.sigma d j ≤ H.vertexPhi d j x) (hc : H.sigma d r ≤ H.vertexPhi d r x) :
    j = r :=
  h.meet_unique hj hr (h.vertex_meet hj hx hb) (h.vertex_meet hr hx hc)

theorem edge_foreign (hj : j ∈ H.groups d) (hp : p ∈ H.G) (hi : H.OnTape p i u)
    (ht : 0 ≤ t) (hu : t ≤ i.len) (hb : H.sigma d j ≤ H.edgePhi d j p i t)
    (hc : H.candidate d p = true) (ho : H.own d j p ≠ true) :
    depth H.P (atLeg (I:=I) d i t) ≤ 4*gammaCF*H.keyPrice d p ∧
    least (u+t) (H.pathCost p-(u+t)) ≤ 5*gammaCF*H.keyPrice d p := by
  obtain ⟨a,b,ha,hb',_⟩ := h.endpoints hp (of_decide_eq_true hc).1
  have hk : label (I:=I) p = some (a,b) := label_iff.mpr ⟨ha,hb'⟩
  have hs := h.walk_sample hp hk hc hi ht hu
  rw [key_label hk]
  exact h.meet_foreign (A:=⟨a,b,u+t,H.pathCost p-(u+t),atLeg (I:=I) d i t⟩) hj (h.edge_meet hj hp hi ht hu hb) hs
    (mem_starts.mpr ⟨p,hp,hc,hk⟩) (fun he => ho (own_iff.mpr ⟨hc,_,hk,he⟩))

theorem edge_ports (hj : j ∈ H.groups d) (hp : p ∈ H.G) (hi : H.OnTape p i u)
    (ht : 0 ≤ t) (hu : t ≤ i.len) (hb : H.sigma d j ≤ H.edgePhi d j p i t) :
    let f := atLeg (I:=I) d i t
    let k := H.ports d j f
    k ∈ H.starts d ∧ H.identified d k j ∧ f k.1 ≤ 2*H.groupPrice d j ∧ f k.2 ≤ 2*H.groupPrice d j :=
  port_iff.mp (h.edge_meet hj hp hi ht hu hb).ports_mem
end Placed
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Placed.edge_unique

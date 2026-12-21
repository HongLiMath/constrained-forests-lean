import BandPorts
/-! Piecewise linear core coordinates on the physical copies. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

def ceilingBand (s : Rat) := s+s/5
def topBand (s : Rat) := s+s/10

theorem band_arith (s : Rat) : 5*ceilingBand s = 6*s ∧ 10*topBand s = 11*s := by
  have h1 : s/5 * 5 = s := Rat.div_mul_cancel (by decide)
  have h2 : s/10 * 10 = s := Rat.div_mul_cancel (by decide)
  unfold ceilingBand topBand
  grind
theorem band_range {s : Rat} (h : 0 < s) : s < topBand s ∧ topBand s < ceilingBand s := by
  have := band_arith s
  grind
theorem band_radius {s d z : Rat} (h : s ≤ least d (ceilingBand s - z)) :
    s ≤ d ∧ 5*z ≤ s := by
  have := band_arith s
  unfold least at h
  split at h <;> grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def nearDist (j : Key I) (p : Trail I) (f : I.Vertex → Rat) :=
  if H.own d j p then 0 else depth (H.footprint d j) f

def phi (j : Key I) (p : Trail I) (f : I.Vertex → Rat) :=
  least (depth H.P f) (ceilingBand (H.sigma d j) - H.nearDist d j p f)

def vertexPhi (j : Key I) (x : I.Vertex) :=
  least (depth H.P (d x)) (ceilingBand (H.sigma d j) - depth (H.footprint d j) (d x))

def edgePhi (j : Key I) (p : Trail I) (i : Leg I.Vertex) (t : Rat) :=
  H.phi d j p (atLeg (I:=I) d i t)

variable {H d} {y : I.Point} {p : Trail I} {j r : Key I} {f g : I.Vertex → Rat}
  {x : I.Vertex} {i : Leg I.Vertex} {s t l : Rat}

theorem own_phi (ho : H.own d j p = true) :
    H.phi d j p f = least (depth H.P f) (ceilingBand (H.sigma d j)) := by
  simp [phi,nearDist,ho,show ∀ a : Rat, a-0=a by intros; grind]

namespace Placed
variable (h : H.Placed d y)
include h
theorem near_shift (hj : j ∈ H.groups d) (hc : Close H.K f g l) (hl : 0 ≤ l) (p : Trail I) :
    H.nearDist d j p f ≤ l + H.nearDist d j p g := by
  unfold nearDist
  split
  · rw [Rat.add_zero]; exact hl
  · exact (hc.restrict (h.footprint_sub j)).shift (h.footprint_ne hj)
theorem phi_shift (hj : j ∈ H.groups d) (hc : Close H.K f g l) (hl : 0 ≤ l) (p : Trail I) :
    H.phi d j p f ≤ l + H.phi d j p g := by
  apply least_move ((hc.restrict h.contained).shift h.exists_term)
  exact (show ∀ a b c l : Rat, b ≤ l+a → c-a ≤ l+(c-b) by intros; grind)
    _ _ _ _ (h.near_shift hj hc.symm hl p)

theorem foot_zero (hx : H.footprint d j x = true) : depth (H.footprint d j) (d x) = 0 := by
  obtain ⟨a,ha,he,_⟩ := nearest ⟨x,hx⟩ (d x)
  have hk := h.footprint_sub _ _ hx
  have ht := depth_le (d x) hx
  rw [h.diag _ hk] at ht
  apply Rat.le_antisymm ht
  rw [he]
  exact h.nn _ _ hk (h.footprint_sub _ _ ha)

theorem phi_vertex (hp : p ∈ H.G) (hx : H.touches p x = true)
    (hj : j ∈ H.groups d) (he : ∀ a, H.K a = true → f a = d x a) :
    H.phi d j p f = H.vertexPhi d j x := by
  have hp' := depth_agree h.exists_term (fun a ha => he a (h.contained a ha))
  have hk := depth_agree (h.footprint_ne hj) (fun a ha => he a (h.footprint_sub j a ha))
  unfold phi vertexPhi nearDist
  rw [hp',hk]
  split
  next ho => rw [h.foot_zero (footprint_iff.mpr ⟨_,hp,ho,hx⟩)]
  rfl

theorem edge_ends (hp : p ∈ H.G) (hi : i ∈ H.tape p) (hj : j ∈ H.groups d) :
    H.edgePhi d j p i 0 = H.vertexPhi d j i.x ∧
    H.edgePhi d j p i i.len = H.vertexPhi d j i.y := by
  have hc := h.step_close (h.ground hp _ hi)
  exact ⟨h.phi_vertex hp (touches_iff.mpr ⟨i,hi,.inl rfl⟩) hj hc.interval_left,
    h.phi_vertex hp (touches_iff.mpr ⟨i,hi,.inr rfl⟩) hj hc.interval_right⟩

theorem edge_shift (hj : j ∈ H.groups d) (p : Trail I) (i : Leg I.Vertex) (he : s ≤ t) :
    H.edgePhi d j p i s ≤ (t-s) + H.edgePhi d j p i t ∧
    H.edgePhi d j p i t ≤ (t-s) + H.edgePhi d j p i s := by
  have hc := interval_diff (K:=H.K) (d i.x) (d i.y) i.len he
  have h0 : 0 ≤ t-s := by grind
  exact ⟨h.phi_shift hj hc h0 p,h.phi_shift hj hc.symm h0 p⟩
end Placed
end Instance.TrailSystem
end ConstrainedForest

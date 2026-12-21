import Footprint
import Location
/-! Certificates for a closed band. Either endpoint of the chosen
nearby candidate is available for comparisons at an interface. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

theorem port_bound {p z g t a b : Rat} (hp : 0 < p) (hg : 11000*g ≤ 1)
    (ht : 200*t ≤ 1) (hz : 5*z ≤ t*p) (ha : a ≤ z+b) (hb : b ≤ (1+g)*p) :
    a ≤ 2*p := by
  have := Rat.mul_le_mul_of_nonneg_right hg (Rat.le_of_lt hp)
  have := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt hp)
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def Meets (j : Key I) (f : I.Vertex → Rat) : Prop :=
  ∃ (A : Spot I.n) (z : Rat), H.BandHit d f A (H.groupPrice d j) z ∧
    (A.a,A.b) ∈ H.starts d ∧ H.identified d (A.a,A.b) j

def portKeys (j : Key I) (f : I.Vertex → Rat) := (H.starts d).filter (fun k =>
  decide (H.identified d k j ∧ f k.1 ≤ 2*H.groupPrice d j ∧ f k.2 ≤ 2*H.groupPrice d j))

def ports (j : Key I) (f : I.Vertex → Rat) :=
  ((H.portKeys d j f).head?).getD j

variable {H d} {j r k : Key I} {f : I.Vertex → Rat}
theorem port_iff : k ∈ H.portKeys d j f ↔
    k ∈ H.starts d ∧ H.identified d k j ∧ f k.1 ≤ 2*H.groupPrice d j ∧ f k.2 ≤ 2*H.groupPrice d j := by
  simp only [portKeys,List.mem_filter,decide_eq_true_eq]

theorem Meets.ports_mem (h : H.Meets d j f) : H.ports d j f ∈ H.portKeys d j f := by
  obtain ⟨A,z,hh,hk,he⟩ := h
  have ha := port_bound hh.max_pos gamma_small (H.theta_tiny d _) hh.radius
    (hh.nearby _ hh.candidate.arms.left).1 hh.terminal_near.1
  have hb := port_bound hh.max_pos gamma_small (H.theta_tiny d _) hh.radius
    (hh.nearby _ hh.candidate.arms.right).1 hh.terminal_near.2
  have hm := port_iff.mpr ⟨hk,he,ha,hb⟩
  unfold ports
  cases hw : H.portKeys d j f with
  | nil => rw [hw] at hm; contradiction
  | cons a xs => exact List.mem_cons_self

namespace Priced
variable (h : H.Priced d)
include h
theorem meet_unique (hj : j ∈ H.groups d) (hr : r ∈ H.groups d)
    (h1 : H.Meets d j f) (h2 : H.Meets d r f) : j = r := by
  obtain ⟨A,z,ha,hk,he⟩ := h1
  obtain ⟨B,w,hb,hl,hf⟩ := h2
  have hs := ha.disjoint hb h.nonneg
  exact h.unique_class hj hr (mem_cluster.mpr ⟨start_key hk,he⟩)
    (h.trans (start_key hk) (start_key hl) (group_key hr) hs hf)

theorem meet_foreign {A : Spot I.n} (hj : j ∈ H.groups d) (h1 : H.Meets d j A.f)
    (ha : A.Short H.P d) (hk : (A.a,A.b) ∈ H.starts d)
    (hd : ¬H.identified d (A.a,A.b) j) :
    depth H.P A.f ≤ 4*gammaCF*A.p H.P d ∧ least A.l A.r ≤ 5*gammaCF*A.p H.P d := by
  obtain ⟨B,w,hb,hl,hf⟩ := h1
  exact (hb.foreign h.nonneg ha rfl (fun he =>
    hd (h.trans (start_key hk) (start_key hl) (group_key hj) he hf))).2

theorem meet_build {A : Spot I.n} {z : Rat} (hj : j ∈ H.groups d)
    (hk : (A.a,A.b) ∈ H.starts d) (he : H.identified d (A.a,A.b) j) (ha : A.Short H.P d)
    (hc : Close H.P f A.f z) (hz : 0 ≤ z) (hr : 5*z ≤ H.sigma d j) (hd : H.sigma d j ≤ depth H.P f) :
    H.Meets d j f := by
  have ht := h.cluster_scale hj (mem_cluster.mpr ⟨start_key hk,he⟩)
  exact ⟨A,z,⟨ha,ht.1,ht.2.1,hc,hz,hr,hd⟩,hk,he⟩
end Priced
end Instance.TrailSystem
end ConstrainedForest

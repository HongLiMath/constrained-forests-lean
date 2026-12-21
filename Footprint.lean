import WalkSample
import IntervalDepth
/-! The vertices of a candidate union, with certificates for the
nearest-candidate computation. Only the original endpoints of copies
need to be collected. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def touches (p : Trail I) (x : I.Vertex) :=
  (H.tape p).any fun i => decide (i.x = x ∨ i.y = x)
def footprint (j : Key I) : I.Cut := fun x =>
  H.G.any (fun p => H.own d j p && H.touches p x)

variable {H d} {p : Trail I} {k j : Key I} {x : I.Vertex}
    {i : Leg I.Vertex} {xs ys : List (Leg I.Vertex)}
theorem touches_iff : H.touches p x = true ↔ ∃ i ∈ H.tape p, i.x = x ∨ i.y = x := by
  simp only [touches,List.any_eq_true,decide_eq_true_eq]
theorem footprint_iff : H.footprint d j x = true ↔
    ∃ p ∈ H.G, H.own d j p = true ∧ H.touches p x = true := by
  simp only [footprint,List.any_eq_true,Bool.and_eq_true]

theorem touches_split (hx : H.touches p x = true) :
    ∃ as bs, H.tape p = as ++ bs ∧
      ∀ (R : Leg I.Vertex → Prop) (a b), Walk R a (H.tape p) b → Walk R a as x ∧ Walk R x bs b := by
  obtain ⟨i,hi,he⟩ := touches_iff.mp hx
  obtain ⟨as,bs,hb⟩ := List.append_of_mem hi
  rcases he with rfl | rfl
  · refine ⟨as,i::bs,hb,?_⟩
    intro R a b h
    obtain ⟨ha,hi,hz⟩ := h.through hb
    exact ⟨ha,.cons hi hz⟩
  · refine ⟨as++[i],bs,by simp [hb],?_⟩
    intro R a b h
    obtain ⟨ha,hi,hz⟩ := h.through hb
    exact ⟨ha.append (.one hi),hz⟩

namespace Placed
variable {y : I.Point} (h : H.Placed d y)
include h
theorem footprint_sub (j : Key I) : sub (H.footprint d j) H.K := by
  intro x hx
  obtain ⟨p,hp,_,ht⟩ := footprint_iff.mp hx
  obtain ⟨i,hi,he⟩ := touches_iff.mp ht
  rcases he with rfl|rfl
  · exact (h.ground hp _ hi).left
  · exact (h.ground hp _ hi).right

omit h in
theorem own_key (hp : p ∈ H.G) (ho : H.own d j p = true) :
    ∃ k ∈ H.cluster d j, label (I:=I) p = some k := by
  obtain ⟨hc,k,hk,hj⟩ := own_iff.mp ho
  exact ⟨k,mem_cluster.mpr ⟨mem_keys.mpr ⟨p,hp,(of_decide_eq_true hc).1,hk⟩,hj⟩,hk⟩
theorem own_bounds (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true) :
    H.fineLabel d (H.keyPrice d p) = H.fineLabel d (H.groupPrice d j) ∧
    H.keyPrice d p ≤ H.groupPrice d j ∧ H.groupPrice d j ≤ 2*H.keyPrice d p ∧
    100*H.sigma d j ≤ H.keyPrice d p := by
  obtain ⟨k,hk,he⟩ := own_key hp ho
  rw [key_label he]
  exact h.cluster_scale hj hk

theorem tape_ne (hp : p ∈ H.G) (hc : H.candidate d p = true) : H.tape p ≠ [] := by
  have h0 := lt_le (of_decide_eq_true hc).1 (h.each _ hp).2
  rw [← h.length hp] at h0
  intro he
  rw [he,span_nil] at h0
  exact Rat.not_lt.mpr Rat.le_refl h0

theorem footprint_ne (hj : j ∈ H.groups d) : ∃ x, H.footprint d j x = true := by
  obtain ⟨p,hp,ho⟩ := h.has_own hj
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (h.tape_ne hp (own_iff.mp ho).1)
  exact ⟨i.x,footprint_iff.mpr ⟨p,hp,ho,touches_iff.mpr ⟨i,hi,.inl rfl⟩⟩⟩

theorem foot_point (hx : H.footprint d j x = true) :
    ∃ A : Spot I.n, (A.a,A.b) ∈ H.cluster d j ∧ A.Short H.P d ∧ A.f = d x ∧
      ∃ p ∈ H.G, H.own d j p = true ∧ label (I:=I) p = some (A.a,A.b) := by
  obtain ⟨p,hp,ho,ht⟩ := footprint_iff.mp hx
  obtain ⟨k,hk,he⟩ := own_key hp ho
  obtain ⟨as,bs,hs,hw⟩ := touches_split ht
  obtain ⟨ha,hb⟩ := h.key_terms (mem_cluster.mp hk).1
  obtain ⟨hl,hr⟩ := hw _ _ _ (h.walk hp he)
  obtain ⟨hx',h1⟩ := h.walk_bound (h.contained _ ha) hl
  have h2 := (h.walk_bound hx' hr).2
  rw [h.sym (h.contained _ ha) hx'] at h1
  refine ⟨⟨k.1,k.2,span as,span bs,d x⟩,hk,
    ⟨h.profile hx',⟨ha,hb,h1,h2⟩,key_pos (mem_cluster.mp hk).1,?_⟩,rfl,p,hp,ho,he⟩
  change span as + span bs - H.fee d k ≤ gammaCF*H.fee d k
  rw [← span_append,← hs,h.length hp,← key_label he]
  exact (of_decide_eq_true (own_iff.mp ho).1).2
end Placed
end ConstrainedForest.Instance.TrailSystem

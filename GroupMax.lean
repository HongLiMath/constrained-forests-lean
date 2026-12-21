import ClassKeys
/-! The scale of the band uses the greatest price in the whole
class, including members that have subsequently been set aside. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

theorem thin_scale {a t p q : Rat} (hp : 0 < p) (ha : 5*a ≤ 1)
    (ht : 200*t ≤ 1) (he : p ≤ q) (hf : q ≤ (1+5*a)*p) : q ≤ 2*p ∧ 100*(t*q) ≤ p := by
  have := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hp)
  have := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt (lt_le hp he))
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
theorem alpha_tiny (p : Rat) : 5*H.alpha d p ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (H.alpha_range d p).2
    (hp_anti (show 3 ≤ L₂ by decide +kernel))) (by decide +kernel)) (by decide +kernel)
theorem theta_tiny (p : Rat) : 200*H.theta d p ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (H.theta_range d p).2.2
    (Rat.mul_le_mul_of_nonneg_left (hp_anti (show 20 ≤ L₂ by decide +kernel))
      (by decide +kernel))) (by decide +kernel)) (by decide +kernel)

def InClass (p : Trail I) (j : Key I) :=
  match label (I:=I) p with
  | some k => decide (H.identified d k j)
  | none => false
def own (j : Key I) (p : Trail I) := H.candidate d p && H.InClass d p j

variable {H d} {p : Trail I} {k j r : Key I}
theorem mem_cluster : k ∈ H.cluster d j ↔ k ∈ H.keys d ∧ H.identified d k j := by
  simp only [cluster,List.mem_filter,decide_eq_true_eq]
theorem own_iff : H.own d j p = true ↔
    H.candidate d p = true ∧ ∃ k, label (I:=I) p = some k ∧ H.identified d k j := by
  unfold own InClass
  cases label (I:=I) p <;> simp

namespace Priced
variable (h : H.Priced d)
include h
theorem high_spec (hj : j ∈ H.groups d) :
    H.high d j ∈ H.cluster d j ∧ ∀ k ∈ H.cluster d j, H.fee d k ≤ H.groupPrice d j := by
  have he := mem_cluster.mpr ⟨group_key hj,h.refl (group_key hj)⟩
  obtain ⟨r,hr⟩ := argmin_exists (w:=fun k => -H.fee d k) ⟨_,he⟩
  obtain ⟨hm,hb⟩ := argmin_spec hr
  unfold groupPrice high
  rw [hr]
  refine ⟨hm,fun k hk => ?_⟩
  exact (show ∀ x y : Rat, -x ≤ -y → y ≤ x by intros; grind) _ _ (hb k hk)
theorem price_pos (hj : j ∈ H.groups d) : 0 < H.groupPrice d j :=
  key_pos (mem_cluster.mp (h.high_spec hj).1).1
theorem sigma_pos (hj : j ∈ H.groups d) : 0 < H.sigma d j :=
  H.scale_positive d (h.price_pos hj)
theorem cluster_scale (hj : j ∈ H.groups d) (hk : k ∈ H.cluster d j) :
    H.fineLabel d (H.fee d k) = H.fineLabel d (H.groupPrice d j) ∧
    H.fee d k ≤ H.groupPrice d j ∧ H.groupPrice d j ≤ 2*H.fee d k ∧
    100*H.sigma d j ≤ H.fee d k := by
  obtain ⟨hm,hb⟩ := h.high_spec hj
  have he : H.fineLabel d (H.fee d k) = H.fineLabel d (H.groupPrice d j) :=
    (mem_cluster.mp hk).2.1.trans (mem_cluster.mp hm).2.1.symm
  have hp := key_pos (mem_cluster.mp hk).1
  exact ⟨he,hb k hk,thin_scale hp (H.alpha_tiny d _) (H.theta_tiny d _)
    (hb k hk) (H.fine_ratio d hp (h.price_pos hj) he)⟩

theorem has_own (hj : j ∈ H.groups d) : ∃ p ∈ H.G, H.own d j p = true := by
  obtain ⟨p,hp,hc,he⟩ := mem_starts.mp (group_start hj)
  exact ⟨p,hp,own_iff.mpr ⟨hc,j,he,h.refl (group_key hj)⟩⟩

theorem own_exists (hp : p ∈ H.G) (hc : H.candidate d p = true) :
    ∃ j ∈ H.groups d, H.own d j p = true := by
  obtain ⟨a,b,ha,hb,_⟩ := h.endpoints hp (of_decide_eq_true hc).1
  have he : label (I:=I) p = some (a,b) := label_iff.mpr ⟨ha,hb⟩
  obtain ⟨j,hj,hk⟩ := h.group_exists (mem_starts.mpr ⟨_,hp,hc,he⟩)
  exact ⟨j,hj,own_iff.mpr ⟨hc,_,he,hk⟩⟩

theorem unique_class (hj : j ∈ H.groups d) (hr : r ∈ H.groups d)
    (hk : k ∈ H.cluster d j) (he : H.identified d k r) : j = r := by
  obtain ⟨hm,hu⟩ := mem_cluster.mp hk
  exact h.group_unique hj hr (h.trans (group_key hj) hm (group_key hr)
    (h.symm hm (group_key hj) hu) he)

theorem own_unique (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hr : r ∈ H.groups d)
    (he : H.own d j p = true) (hf : H.own d r p = true) : j = r := by
  obtain ⟨hc,k,hk,hj'⟩ := own_iff.mp he
  obtain ⟨_,l,hl,hr'⟩ := own_iff.mp hf
  have := Option.some.inj (hl.symm.trans hk)
  subst l
  exact h.unique_class hj hr
    (mem_cluster.mpr ⟨start_key (mem_starts.mpr ⟨_,hp,hc,hk⟩),hj'⟩) hr'

end Priced
end Instance.TrailSystem
end ConstrainedForest

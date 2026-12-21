import CoreFees
/-! Every vertex on a green walk is within twice its owner price
of a designated terminal of the same core. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
variable {α : Type}

theorem Walk.radius_bound {R : Leg α → Prop} {x y : α} {xs : List (Leg α)}
    (w : Walk R x xs y) (f : α → Rat)
    (h : ∀ i ∈ xs, 0 ≤ i.len ∧ f i.y ≤ i.len+f i.x) :
    f y ≤ span xs+f x ∧ ∀ i ∈ xs, f i.x ≤ span xs+f x ∧ f i.y ≤ span xs+f x := by
  induction w with
  | nil => rw [span_nil,Rat.zero_add]; exact ⟨Rat.le_refl,by simp⟩
  | @cons i is z hi hw ih =>
    have ht := fun j (hj : j ∈ is) => h j (List.mem_cons_of_mem _ hj)
    have hn : 0 ≤ span is := rs_nonneg (fun _ hj => (ht _ hj).1)
    obtain ⟨ha,hb⟩ := h i List.mem_cons_self
    obtain ⟨hc,hd⟩ := ih ht
    rw [span_cons]
    have he : span is + f i.y ≤ i.len + span is + f i.x := by grind
    refine ⟨Rat.le_trans hc he,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · grind
    · exact ⟨Rat.le_trans (hd j hj).1 he,Rat.le_trans (hd j hj).2 he⟩

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def ownerPrice (j : Key I) := H.rounded d (H.groupPrice d j)
variable {H d} {p : Trail I} {j k : Key I} {y : I.Point} {s : LineSeg I}

theorem end_sites (hp : p ∈ H.G) (ho : H.own d j p = true)
    (hk : label (I:=I) p = some k) : H.sites d j k.1 = true ∧ H.sites d j k.2 = true := by
  obtain ⟨hc,r,hr,he⟩ := own_iff.mp ho
  have := Option.some.inj (hr.symm.trans hk)
  subst r
  have hh := mem_starts.mpr ⟨p,hp,hc,hk⟩
  exact ⟨sites_iff.mpr ⟨_,hh,he,.inl rfl⟩,sites_iff.mpr ⟨_,hh,he,.inr rfl⟩⟩

namespace Placed
variable (h : H.Placed d y)
include h
theorem owner_bound (hj : j ∈ H.groups d) :
    0 < H.ownerPrice d j ∧ H.groupPrice d j ≤ H.ownerPrice d j := by
  have hp := h.price_pos hj
  have hl := (H.rounded_bound d hp).1
  exact ⟨lt_le hp hl,hl⟩
theorem green_length (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true) :
    H.pathCost p ≤ 2*H.ownerPrice d j :=
  Rat.le_trans (h.own_band hp hj ho).2 (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (h.own_bounds hp hj ho).2.1 (h.owner_bound hj).2) (by decide +kernel))

theorem all_reached (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true)
    (hk : label (I:=I) p = some k) :
    d k.1 k.2 ≤ 2*H.ownerPrice d j ∧ ∀ e ∈ H.parts d p,
      e.x.dist d k.1 ≤ 2*H.ownerPrice d j ∧ e.y.dist d k.1 ≤ 2*H.ownerPrice d j := by
  obtain ⟨hl,hr⟩ := end_sites hp ho hk
  have ha := h.sites_sub j _ hl
  have hb := h.sites_sub j _ hr
  have he := (h.reassemble hp hk).radius_bound (fun x => x.dist d k.1) (fun _ hi =>
    ⟨(h.part_straight hp hi).nn,((h.part_straight hp hi).step _ ha).2⟩)
  simp only [Pin.dist,h.parts_length hp,h.terminal_metric.diag _ ha,Rat.add_zero,
    h.terminal_metric.symm hb ha] at he
  have hh := h.green_length hp hj ho
  exact ⟨Rat.le_trans he.1 hh,fun e hm =>
    ⟨Rat.le_trans (he.2 e hm).1 hh,Rat.le_trans (he.2 e hm).2 hh⟩⟩

theorem green_ball (hj : j ∈ H.groups d) (hs : s ∈ H.belonging d j) :
    ∃ a, H.sites d j a = true ∧ s.x.dist d a ≤ 2*H.ownerPrice d j ∧
      s.y.dist d a ≤ 2*H.ownerPrice d j := by
  obtain ⟨p,hp,hg,hm⟩ := mem_belonging.mp hs
  have ho := (green_iff.mp hg).2.1
  obtain ⟨k,_,hk⟩ := own_key hp ho
  exact ⟨k.1,(end_sites hp ho hk).1,(h.all_reached hp hj ho hk).2 s hm⟩

theorem site_partner (hj : j ∈ H.groups d) {a : I.Vertex} (ha : H.sites d j a = true) :
    ∃ k ∈ H.starts d, H.identified d k j ∧ (k.1 = a ∨ k.2 = a) ∧
      d k.1 k.2 ≤ 2*H.ownerPrice d j := by
  obtain ⟨k,hk,he,hv⟩ := sites_iff.mp ha
  obtain ⟨p,hp,hc,hl⟩ := mem_starts.mp hk
  exact ⟨k,hk,he,hv,(h.all_reached hp hj (own_iff.mpr ⟨hc,k,hl,he⟩) hl).1⟩
end Placed
end Instance.TrailSystem
end ConstrainedForest

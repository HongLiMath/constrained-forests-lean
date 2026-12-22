import TotalSurcharge
/-! The two fine children used to orient a green group. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet Strata
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (j : Key I)
def anchor (j : Key I) (b : Bool) := if b then j.2 else j.1
def fineSide (b : Bool) : I.Cut := tab fun a =>
  H.P a && decide (H.fineBott d (anchor j b) a < H.fineBott d j.1 j.2)
def flipKey (b : Bool) (k : Key I) := H.fineSide d j b k.2
def flipTrail (b : Bool) (p : Trail I) :=
  match label (I:=I) p with
  | none => false
  | some k => H.flipKey d j b k
def sideDist (b : Bool) (x : Pin I) := depth (H.fineSide d j b) (x.dist d)
variable {H d j} {k : Key I} {x z : I.Vertex} {b : Bool}
theorem side_iff : H.fineSide d j b x = true ↔ H.P x = true ∧
    H.fineBott d (anchor j b) x < H.fineBott d j.1 j.2 := by simp [fineSide]
theorem side_sub (H : I.TrailSystem) (d : Table I.n) (j : Key I) (b : Bool) :
    sub (H.fineSide d j b) H.P := fun _ hx => (side_iff.mp hx).1

namespace Priced
variable (h : H.Priced d) (hj : j ∈ H.groups d)
include h hj
theorem anchor_mem (b : Bool) : H.fineSide d j b (anchor j b) = true := by
  obtain ⟨h1,h2⟩ := h.key_terms (group_key hj)
  have hc : H.P (anchor j b) = true := by unfold anchor; split <;> assumption
  exact side_iff.mpr ⟨hc,by rw [(H.fine_ultra d h.nonneg).diag _ hc]; exact H.fine_pos d (key_pos (group_key hj))⟩
theorem side_live (b : Bool) : Live (H.fineSide d j b) := ⟨_,h.anchor_mem hj b⟩

theorem sides_far (hx : H.fineSide d j b x = true) (hz : H.fineSide d j (!b) z = true) :
    H.fineBott d j.1 j.2 ≤ H.fineBott d x z := by
  obtain ⟨h1,h2⟩ := h.key_terms (group_key hj)
  obtain ⟨hx',hu⟩ := side_iff.mp hx
  obtain ⟨hz',hv⟩ := side_iff.mp hz
  have hm := H.fine_ultra d h.nonneg
  apply Rat.not_lt.mp
  intro ht
  have hh := hm.via (H.side_sub d j b _ (h.anchor_mem hj b)) hx' hz' hu ht
  have hd := H.side_sub d j (!b) _ (h.anchor_mem hj (!b))
  rw [hm.symm hd hz'] at hv
  have he := hm.via (H.side_sub d j b _ (h.anchor_mem hj b)) hz' hd hh hv
  cases b
  · exact Rat.not_lt.mpr Rat.le_refl he
  · exact Rat.not_lt.mpr (by change H.fineBott d j.1 j.2 ≤ H.fineBott d j.2 j.1
                             rw [hm.symm h1 h2]; exact Rat.le_refl) he

theorem sides_disjoint (b : Bool) : disj (H.fineSide d j b) (H.fineSide d j (!b)) := by
  intro a ha
  apply Bool.eq_false_iff.mpr
  intro hb
  have he := h.sides_far hj ha hb
  rw [(H.fine_ultra d h.nonneg).diag _ (H.side_sub d j b _ ha)] at he
  exact Rat.not_le.mpr (H.fine_pos d (key_pos (group_key hj))) he

theorem key_sides (hk : k ∈ H.keys d) (he : H.identified d k j) (b : Bool) :
    (H.fineSide d j b k.1 = true ∧ H.fineSide d j (!b) k.2 = true) ∨
    (H.fineSide d j b k.2 = true ∧ H.fineSide d j (!b) k.1 = true) := by
  have hm : Same (H.fineBott d) j.1 j.2 k.1 k.2 := h.symm hk (group_key hj) he
  obtain ⟨ha,hc⟩ := h.key_terms hk
  cases b <;> simp only [side_iff,ha,hc,true_and,anchor,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_true,if_false]
  · exact hm.2
  · exact hm.2.elim (fun hh => .inr hh.symm) (fun hh => .inl hh.symm)

theorem orient_key (hk : k ∈ H.keys d) (he : H.identified d k j) (b : Bool) :
    H.fineSide d j b (anchor k (H.flipKey d j b k)) = true ∧
    H.fineSide d j (!b) (anchor k (!(H.flipKey d j b k))) = true := by
  rcases h.key_sides hj hk he b with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have hh := h.sides_disjoint hj (!b) _ hr
    rw [Bool.not_not] at hh
    rw [flipKey,hh]; exact ⟨hl,hr⟩
  · rw [flipKey,hl]; exact ⟨hl,hr⟩

theorem across_sides (hx : H.fineSide d j b x = true) (hz : H.fineSide d j (!b) z = true) :
    H.groupPrice d j - 5*H.alpha d (H.groupPrice d j)*H.groupPrice d j ≤ d x z := by
  have ha := (side_iff.mp hx).1
  have hb := (side_iff.mp hz).1
  have hh : H.fineLabel d (H.groupPrice d j) = H.fineBott d j.1 j.2 :=
    (mem_cluster.mp (h.high_spec hj).1).2.1
  apply Rat.le_trans _ (bott_le h.nonneg ha hb)
  exact H.unround d (h.price_pos hj) (bott_nonneg h.nonneg ha hb)
    (by rw [hh]; exact h.sides_far hj hx hz)
end Priced
end ConstrainedForest.Instance.TrailSystem

import Directions
/-! Length certificates from the two located interfaces. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
namespace Instance.TrailSystem.Placed
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point} (h : H.Placed d y)
include h
theorem own_interface (hp : p ∈ H.G) (hj : j ∈ H.groups d) (ho : H.own d j p = true)
    (hq : q ∈ H.tiles d p) (hb : H.breaksTile d j p q = true) :
    Heights (H.pathCost p) (H.excessLength d p) (H.beforeAt d j p q) (H.cutoff d j) ∧
    q.first < H.beforeAt d j p q ∧ H.beforeAt d j p q < q.last := by
  obtain ⟨hl,hr,he⟩ := h.interface_spec hp hj hq hb
  have ht := lt_lt (h.cutoff_regular hj).hi (band_range (h.sigma_pos hj)).2
  change H.phi d j p (H.atInterface d j p q) = _ at he
  rw [own_phi ho] at he
  have hf : q.height H.P d (H.interfaceAt d j p q) = H.cutoff d j := by
    exact (show ∀ a b s : Rat, least a b = s → s < b → a=s by
      intro a b s hh hlt
      unfold least at hh; split at hh <;> grind) _ _ _ he ht
  have hh := h.height_bounds hp hq (own_iff.mp ho).1 (h.interface_on hp hj hq hb)
  rw [hf] at hh
  have ha : ∀ r s t : Rat, s < t → r+s < r+t := by intros; grind
  exact ⟨hh,ha _ _ _ hl,ha _ _ _ hr⟩

theorem left_length (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hq : q ∈ H.ins d j p) :
    let l := H.beforeAt d j p q
    l < H.pathCost p/2 ∧ H.cutoff d j ≤ l ∧ l ≤ H.cutoff d j + H.excessLength d p := by
  obtain ⟨hb,hs⟩ := h.entrance_side hp hj hg hq
  obtain ⟨ht,_,hl⟩ := h.own_interface hp hj (green_iff.mp hg).2.1 (List.mem_filter.mp hq).1 hb
  refine ⟨lt_le hl hs,?_⟩
  have aux : ∀ c e l z : Rat, Heights c e l z → l < c/2 → z ≤ l ∧ l ≤ z+e := by
    intro c e l z hh he
    have := twice_half c
    have h1 := hh.upper
    have h2 := hh.lower
    rw [least,if_pos (show l ≤ c-l by grind)] at h1 h2
    exact ⟨h1,h2⟩
  exact aux _ _ _ _ ht (lt_le hl hs)

theorem right_length (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hq : q ∈ H.outs d j p) :
    let l := H.pathCost p-H.beforeAt d j p q
    H.pathCost p/2 < H.beforeAt d j p q ∧ H.cutoff d j ≤ l ∧
      l ≤ H.cutoff d j + H.excessLength d p := by
  obtain ⟨hb,hs⟩ := h.leaving_side hp hj hg hq
  obtain ⟨ht,hl,_⟩ := h.own_interface hp hj (green_iff.mp hg).2.1 (List.mem_filter.mp hq).1 hb
  refine ⟨le_lt hs hl,?_⟩
  have aux : ∀ c e l z : Rat, Heights c e l z → c/2 < l → z ≤ c-l ∧ c-l ≤ z+e := by
    intro c e l z hh he
    have := twice_half c
    have h1 := hh.upper
    have h2 := hh.lower
    rw [least,if_neg (show ¬ l ≤ c-l by grind)] at h1 h2
    exact ⟨h1,h2⟩
  exact aux _ _ _ _ ht (le_lt hs hl)
end Instance.TrailSystem.Placed
end ConstrainedForest

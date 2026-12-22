import CycleWinner
/-! Once the purchases and the unselected tree edges are free, every residual demand uses three selected edges. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable [DecidableEq α]

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {Z : BSet α} {d : BSet α → Bool} {i j k a : Edge α}

variable {C D : Graph α} {p : Edge α → Rat} {q : Nat} {u : List Bool}

namespace Palette
variable (h : Palette V T S C d q)
include h

theorem no_bridge (hi : i ∈ C) (hh : Stable S X) (hb : Bridge T i X) : False := by
  have hs : Circular.Concordant V X (shore V T i) :=
    fun _ hx _ hy => hb.agree (h.tree.fundamental (h.space _ hi)) h.tree.connected hx hy
  obtain ⟨a,ha,he⟩ := h.hit _ hi
  exact (straddles_eq.mp he) (Circular.same_stable hs h.buy hh _ ha)

theorem pair_zero (hi : i ∈ colorSet V T S C d p) (hj : j ∈ colorSet V T S C d p)
    (hh : Stable S X) (hb : TwoEdges T X i j) : d X=false := by
  have hu := hb.rep h.tree
  rw [h.requirement.agree hu]
  exact h.uniform hi hj (code_iff_stable.mpr (Circular.same_stable hu h.buy hh))

theorem residual (hh : Stable S X)
    (hc : ∀ i ∈ T, X i.1 ≠ X i.2 → i ∈ colorSet V T S C d p)
    (hd : d X=true) : 3 ≤ width T X := by
  by_cases h0 : width T X=0
  · have := h.requirement.zero (h.tree.connected _ (stable_iff.mpr h0))
    simp [hd] at this
  by_cases h1 : width T X=1
  · obtain ⟨i,hi⟩ := one_edge h1
    exact False.elim (h.no_bridge (List.mem_filter.mp (hc i hi.edge hi.crosses)).1 hh hi)
  by_cases h2 : width T X=2
  · obtain ⟨i,j,hi⟩ := FG.two_edges h.tree.distinct h2
    have := h.pair_zero (hc i hi.fst hi.falls) (hc j hi.snd hi.symm.falls) hh hi
    simp [hd] at this
  omega

theorem at_least_three (hh : Stable S X)
    (hc : ∀ i ∈ T, X i.1 ≠ X i.2 → i ∈ colorSet V T S C d p)
    (hd : d X=true) : 3 ≤ width (colorSet V T S C d p) X := by
  apply Nat.le_trans (h.residual hh hc hd)
  apply length_included (h.tree.distinct.filter _)
  intro i hi
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨hc _ ha (straddles_eq.mp hb),hb⟩

#print axioms at_least_three
end Palette
end ConstrainedForest.FG

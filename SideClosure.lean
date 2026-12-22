import TwoPrices
/-! A regular top or one of its children contains both fine sides as soon as it meets both. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {k : Key I} {x z y' : I.Vertex} {b : Bool} {p : Trail I}

namespace Priced
variable (h : H.Priced d) (hk : k ∈ H.groups d)
include h hk

theorem side_close (hx : H.fineSide d k b x=true) (hy : H.fineSide d k b y'=true) :
    H.fineBott d x y' < H.fineBott d k.1 k.2 := by
  have hu := H.fine_ultra d h.nonneg
  have ht := (side_iff.mp hx).2
  have ha := H.side_sub d k b _ (h.anchor_mem hk b)
  have hx' := (side_iff.mp hx).1
  rw [hu.symm ha hx'] at ht
  exact hu.via hx' ha (side_iff.mp hy).1 ht (side_iff.mp hy).2

theorem side_separated (hx : H.fineSide d k b x=true) (hz : H.fineSide d k (!b) z=true) :
    0 < H.coarseBott d x z := by
  obtain ⟨ha,hb⟩ := h.key_terms (group_key hk)
  have ht : H.coarseBott d k.1 k.2 ≤ H.coarseBott d x z := by
    apply Rat.not_lt.mp
    intro he
    exact Rat.not_lt.mpr (h.sides_far hk hx hz)
      (H.child_nested d h.nonneg ha hb (side_iff.mp hx).1 (side_iff.mp hz).1 he)
  have hp := key_pos (group_key hk)
  exact lt_le (lt_le hp (H.rounded_bound d hp).1) ht

theorem regular_carry (hc : H.Coarse d L) (hq : q ∈ L) (hf : H.bufferAt d q.p=false)
    (hx : H.fineSide d k b x=true) (hz : H.fineSide d k (!b) z=true)
    (hx' : q.top x=true) (hz' : q.top z=true) (hy : H.fineSide d k b y'=true) :
    H.coarseBott d x y' < q.p := by
  have hv := (hc.member _ hq).2.2.close x z hx' hz'
  have ht := lt_le (h.side_close hk hx hy) (h.sides_far hk hx hz)
  have hu := (side_iff.mp hx).1
  have hw := (side_iff.mp hz).1
  have hy' := (side_iff.mp hy).1
  by_cases hh : q.p ≤ H.coarseBott d x z
  · have he := Rat.le_antisymm hv hh
    have hp := coarse_pos_inv h.nonneg hu hw (h.side_separated hk hx hz)
    rw [←he] at hf ⊢
    exact H.regular_child d h.nonneg hu hw hu hy' hp ((H.flag_eq d hp).symm.trans hf) ht
  · apply le_lt _ (Rat.not_le.mp hh)
    apply Rat.not_lt.mp
    intro he
    exact Rat.not_lt.mpr (Rat.le_of_lt ht) (H.child_nested d h.nonneg hu hy' hu hw he)
end Priced
end ConstrainedForest.Instance.TrailSystem

import TileCounts
/-! Effective coverage of one large merger by the selected blocks. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def omitted := leftover q.kids (H.blocks d M xs q N)
def residualArity : Rat := ((H.omitted d M xs q N).length:Rat) + ((H.blocks d M xs q N).length:Rat)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}
theorem coverage_arith {a b k u f l s : Nat} {r : Rat}
    (h1 : k ≤ 2*a) (h2 : r + (b:Rat) = (a:Rat)) (h3 : 2*b ≤ f + 8*(l+10)*s)
    (h4 : u+f=k) (hr : 0 ≤ r) :
    (u:Rat) ≤ 8*((l:Rat)+10)*(r+(s:Rat)) := by
  have h1' : (k:Rat) ≤ 2*(a:Rat) := by exact_mod_cast h1
  have h3' : 2*(b:Rat) ≤ (f:Rat)+8*((l:Rat)+10)*(s:Rat) := by exact_mod_cast h3
  have h4' : (u:Rat)+(f:Rat) = (k:Rat) := by exact_mod_cast h4
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=l)) hr
  grind

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

include hb
theorem block_size (xs : List (Link I)) :
    chainSize*(H.blocks d M xs q N).length ≤ (H.blocks d M xs q N).flatten.length ∧
    2*(H.chainSlots d M xs q N).length ≤
      (H.blocks d M xs q N).flatten.length+8*(chainSize+10)*(H.strands d M xs q N).length := by
  have hd := (h.position_family hm hq hn xs).unique
  have hc := (h.strand_cover hm hq hn xs).toGrouping.flat_length (hd.sublist List.filter_sublist)
  rw [← hc]
  apply chain_total
  intro W hw
  have w := h.strand_spec hm hq hn hb hw
  rw [← w.size]
  exact w.tile_sizes h hm (h.coarse.member q hq).2.1

theorem coverage (xs : List (Link I)) :
    ((H.omitted d M xs q N).length:Rat) ≤ 8*((chainSize:Rat)+10)*H.chainWaste d M xs q N := by
  have hh := h.position_family hm hq hn xs
  have hd := (h.coarse.member q hq).2.1.unique
  have he : q.kids.length ≤ 2*(H.positions d M xs q N).length := by
    rw [← hh.flat_length hd]
    apply pair_limit
    intro P hp
    rcases h.slot_shape hm hq hn hp with ⟨_,_,rfl⟩|⟨_,_,rfl,_⟩ <;> simp
  exact coverage_arith he (gaps_accounted hh.unique (Subfamily.filtered hh.unique _))
    (h.block_size hm hq hn hb xs).2 (left_accounted hd (h.block_pieces hm hq hn hb xs))
    (rs_nonneg (fun _ _ => ind_nonneg _))

end Placed
end ConstrainedForest.Instance.TrailSystem

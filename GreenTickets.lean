import RegionTickets
/-! Each green path contributes to at most one core at the source of its own ticket. All sums preserve occurrence multiplicities. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

variable {p : Trail I}

theorem local_invoice (hr : r ∈ H.sourceBook L a) (he : e ∈ H.inventory d M) :
    0 ≤ ind (e.localAt r)*(e.rate H*H.sourcePrice d L a r e) := by
  cases hh : e.localAt r with
  | false => rw [ind_false,Rat.zero_mul];exact Rat.le_refl
  | true =>
    rw [ind_true,Rat.one_mul]
    exact Rat.mul_nonneg (rate_nn h.placed h.ready he)
      (g.source_price_nn hr _ (List.mem_filter.mpr ⟨he,hh⟩))

theorem green_invoice (hr : r ∈ H.regionList L a) (hp : p ∈ H.G) :
    rs (H.atSource d L a r) (fun j => I.copySize*(if H.green d j p then H.pathCost p else 0)) ≤
      ind ((Link.path p).localAt r)*((Link.path p).rate H*H.sourcePrice d L a r (.path p)) := by
  obtain ⟨hs,hh⟩ := Sampled.proper_region.mp hr
  by_cases hu : ∃ j ∈ H.atSource d L a r, H.green d j p=true
  · obtain ⟨j,hj,ht⟩ := hu
    obtain ⟨hk,he⟩ := atSource_iff.mp hj
    have hd : (H.atSource d L a r).Nodup := h.placed.groups_nodup.filter _
    have hf := ((g.green_source h.placed.toPriced hk hp ht).mpr he).1
    rw [rs_single hd hj,if_pos ht,(List.mem_filter.mp hf).2,ind_true,Rat.one_mul,
      sourcePrice,if_neg (by simp [hh])]
    · exact Rat.mul_le_mul_of_nonneg_left ((Link.path p).length_bound H d) (Rat.le_of_lt I.copy_pos)
    intro k hu hn
    have hc : H.green d k p≠true := fun hx => hn
      (h.placed.own_unique hp (atSource_iff.mp hu).1 hk (green_iff.mp hx).2.1 (green_iff.mp ht).2.1)
    simp [hc,Rat.mul_zero]
  rw [rs_eq_zero]
  · exact g.local_invoice h hs (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,hp,rfl⟩)))
  intro j hj
  rw [if_neg (fun he => hu ⟨_,hj,he⟩),Rat.mul_zero]

theorem green_tickets (hr : r ∈ H.regionList L a) :
    rs (H.atSource d L a r) (H.inCost d) ≤ H.sourceJ d M L a r := by
  have hs := (Sampled.proper_region.mp hr).1
  unfold inCost
  simp only [←rs_smul]
  rw [rs_swap,sourceJ,localSpend,localList,rs_filter,inventory,rs_cons,rs_append,rs_map]
  apply (show ∀ a b c d : Rat, a ≤ c → 0 ≤ b → 0 ≤ d → a ≤ b+(c+d) by intros;grind)
  · exact rs_mono fun _ hp => g.green_invoice h hr hp
  · exact g.local_invoice h hs List.mem_cons_self
  exact rs_nonneg fun _ he => g.local_invoice h hs
    (List.mem_cons_of_mem _ (List.mem_append_right _ he))
#print axioms green_tickets

end Prepared
end ConstrainedForest.Instance.TrailSystem

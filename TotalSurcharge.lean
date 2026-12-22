import PathSurcharge
/-! Accumulated excess and non-green link prices. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Strata Off
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {y : I.Point}
    {e : Link I} {q : Branch I.n} {L : Book I.n}

theorem Link.extra_nn (H : I.TrailSystem) (d : Table I.n) (e : Link I) :
    0 ≤ e.extraCost H d := by
  unfold extraCost; split
  · exact e.premium_nn H d
  · exact Rat.le_refl

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm

theorem in_price (he : e ∈ H.inventory d M) : 0 ≤ e.price H d := by
  rcases List.mem_cons.mp he with rfl|he
  · exact Rat.le_refl
  rcases List.mem_append.mp he with he | he
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    rw [Link.path_price]
    exact H.rounded_nonneg d (h.each _ hp).1
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨hx,hy,_⟩ := (h.outer_table hm).valid a ha
    exact (H.coarse_ultra d h.nonneg).nn _ _ hx hy

theorem extra_bound :
    0 ≤ H.Jex d M ∧ H.Jex d M ≤ H.Dstar d + H.zCost d M := by
  refine ⟨rs_nonneg (fun e he => Rat.mul_nonneg (rate_nn h hm he) (e.extra_nn H d)),?_⟩
  rw [Jex,spend_sum]
  have ha : (Link.access M.root).extraCost H d = 0 := by
    simp [Link.extraCost,Link.live,Link.price,Link.src,Link.dst,pairFee,
      Rat.not_lt.mpr (Rat.le_refl (a:=(0:Rat)))]
  rw [ha,Rat.mul_zero,Rat.zero_add]
  refine price_add (Rat.le_trans ?_ h.paid) ?_
  · exact Rat.mul_le_mul_of_nonneg_left (rs_mono (fun _ hp => h.extra_path hp))
      (Rat.le_of_lt I.copy_pos)
  · apply rs_mono
    intro e he
    obtain ⟨hx,hy,hc⟩ := (h.outer_table hm).valid _ he
    exact Rat.mul_le_mul_of_nonneg_left (h.extra_table hx hy) hc

theorem gray_bound :
    0 ≤ H.Jng d M ∧ H.Jng d M ≤ (1+2*lambdaC)*H.omittedCost d + H.zPremium d M := by
  constructor
  · apply rs_nonneg
    intro e he
    apply Rat.mul_nonneg (rate_nn h hm he)
    rw [Link.grayCost]
    split
    · exact Rat.le_refl
    · exact h.in_price hm he
  rw [Jng,spend_sum]
  have ha : (Link.access M.root).grayCost H d = 0 := rfl
  rw [ha,Rat.mul_zero,Rat.zero_add]
  apply price_add
  · rw [omittedCost,← Rat.mul_assoc,Rat.mul_comm _ I.copySize,Rat.mul_assoc,← rs_smul H.G (1+2*lambdaC)]
    exact Rat.mul_le_mul_of_nonneg_left (rs_mono (fun _ hp => h.gray_path hp)) (Rat.le_of_lt I.copy_pos)
  · apply rs_mono
    intro e he
    obtain ⟨hx,hy,hc⟩ := (h.outer_table hm).valid _ he
    exact Rat.mul_le_mul_of_nonneg_left (h.pays_level hx hy) hc

theorem z_total (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    H.zCost d M ≤ 1000000*outerFactor*H.massCost := by
  rw [Rat.mul_assoc]
  exact Rat.le_trans (h.z_bounds hm).2.2
    (Rat.mul_le_mul_of_nonneg_left (h.exterior_cost hb) (by decide +kernel))

theorem gray_total (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    H.Jng d M ≤ 2*wasteFactor*H.massCost + 1000000*outerFactor*H.massCost := by
  refine Rat.le_trans (h.gray_bound hm).2 (price_add ?_
    (Rat.le_trans (h.z_bounds hm).2.1 (h.z_total hm hb)))
  exact (show ∀ a b c l : Rat, 0 ≤ a → a ≤ b*c → 11000*l ≤ 1 → (1+2*l)*a ≤ 2*b*c by
    intro a b c l ha _ hl
    have := Rat.mul_le_mul_of_nonneg_right hl ha
    grind) _ _ _ _ omitted_nn (h.omitted_small hb) lC_small

theorem extra_total (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    H.Jex d M ≤ gammaCF^90*H.massCost + 1000000*outerFactor*H.massCost :=
  Rat.le_trans (h.extra_bound hm).2 (price_add hb (h.z_total hm hb))

end Placed
end ConstrainedForest.Instance.TrailSystem

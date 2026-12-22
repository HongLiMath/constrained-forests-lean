import BuyProbability
/-! The unconditional marginal at every child dominates its share of the joint records. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def quota := if coveredBy q.top o.child then sigma0*H.joint d M L a q S o else 0

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit t h in
theorem quota_total (_hq : q ∈ H.ordList L a) :
    rs (rises (H.sourceBook L a)) (H.quota d M L a q S) =
    sigma0*rs (ascent (H.sourceBook L a) q) (H.joint d M L a q S) := by
  rw [ascent,rs_filter,←rs_smul]
  apply rs_congr
  intro o _
  unfold quota
  cases coveredBy q.top o.child <;> simp

theorem quota_nn (ho : o ∈ rises (H.sourceBook L a)) :
    0 ≤ H.quota d M L a q S o := by
  unfold quota
  split
  next hc =>
    exact Rat.mul_nonneg (Rat.le_of_lt sigma_pos)
      (t.joint_nn h (List.mem_filter.mpr ⟨ho,hc⟩))
  exact Rat.le_refl

theorem quota_cap (hq : q ∈ H.ordList L a) :
    rs (rises (H.sourceBook L a)) (H.quota d M L a q S) ≤ 1/32 := by
  rw [quota_total hq]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (t.joint_total h hq)
    (Rat.le_of_lt sigma_pos)) (by decide +kernel)

include hi
theorem buy_hit (hq : q ∈ H.ordList L a) (ho : o ∈ rises (H.sourceBook L a)) :
    H.quota d M L a q S o ≤ (H.buyLaw d M L a S o).event (H.markedHit d M L a q S o) := by
  have hn : 0 ≤ (H.buyLaw d M L a S o).event (H.markedHit d M L a q S o) :=
    (h.buy_valid L a S o).lower (fun _ _ => ind_nonneg _)
  unfold quota
  split
  next hc =>
    have ha : o ∈ ascent (H.sourceBook L a) q := List.mem_filter.mpr ⟨ho,hc⟩
    by_cases hp : 0 < H.joint d M L a q S o
    · have ht := targeted_iff.mpr ⟨hq,covered_iff.mp hc,hp⟩
      have hb := (ordinary_iff.mp (t.target_low h ho ht).1).2
      unfold markedHit
      simp only [buyLaw,hb,↓reduceIte,decide_eq_true ht,Bool.true_and]
      rw [PrefixLaw.chance (h.buy_rates _) buy_cap_pos (t.target_nested h hi ho) ht]
      have he : rs (H.localList d M o.parent)
          (fun e => H.buyRate e*ind (H.aimBit d M L a S o q e))
          = buyScale * H.oppositeMass d M L a q S o := by
        rw [oppositeMass,sourceCut_sum,←rs_smul]
        exact rs_congr fun _ _ => Rat.mul_assoc _ _ _
      rw [he]
      exact buy_enough (t.joint_bound h hq ha).1 (t.joint_bound h hq ha).2
    rw [Rat.le_antisymm (Rat.not_lt.mp hp) (t.joint_nn h ha),Rat.mul_zero]
    exact hn
  exact hn
#print axioms buy_hit

end Sampled
end ConstrainedForest.Instance.TrailSystem

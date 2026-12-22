import MixedCharge
/-! Inactive weight in the common starting book for all second-pass trials. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (D : PairSolver I) (N : Decomposer (Link I)) (q r : Branch I.n)

def waitingRate := 4*ξ+10*μ+firstPower 190+firstPower 80

variable {H d M D N q r} {L : Book I.n} {A B : I.Cut} {v : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
    (hd : Matching.Edmonds D)
include h hi ht hn hd

theorem second_waiting (hl : F ≤ C + H.largeBill d M D)
    (hf : F ≤ C+rs (H.discounted d (H.firstRegions d M) (H.firstSources d M N))
      (Link.length H d)) :
    waitingSum (H.mixed d M D N) (H.secondActive d M N) ≤ waitingRate*W := by
  have hv := h.mixed_pass hi ht hn hd
  change rs (Strata.splice H.P (H.book d) (H.mix d M D N))
      (fun q => waiting q (H.secondActive d M N)) ≤ _
  rw [hv.sum]
  refine Rat.le_trans (rs_mono (fun _ hq => h.inactive_point hi ht hn hd hq)) ?_
  rw [rs_add,rs_add,rs_add,waitingRate,Rat.add_mul,Rat.add_mul,Rat.add_mul]
  exact price_add (price_add (price_add (h.residual_budget hi hd hl) hi.buffers)
    (h.first_missing hi)) (h.first_rejection hi ht hn hf)

#print axioms second_waiting
#print axioms second_participants

end Arena
end ConstrainedForest.Instance.TrailSystem

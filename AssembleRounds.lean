import PreparedBook
/-! Instantiating the stable pass on the actual mixture of first-pass and large-arity substitutions. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (D : PairSolver I) (N : Decomposer (Link I)) (q r : Branch I.n)

def preparedBook := H.finalBook d M (H.mixed d M D N) (H.secondActive d M N) N
def ordinaryFlag := H.isOrdinary d M (H.mixed d M D N) (H.secondActive d M N) N
def firstCost := rs (H.discounted d (H.firstRegions d M) (H.firstSources d M N)) (Link.length H d)
def roundCost := H.secondCost d M (H.mixed d M D N) (H.secondActive d M N) N
def roundRows := H.secondRows d M (H.mixed d M D N) (H.secondActive d M N)

variable {H d M D N q r} {L : Book I.n} {A B : I.Cut} {v : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
    (hd : Matching.Edmonds D)
include h hi ht hn hd

theorem small_start : H.SmallStart d M (H.mixed d M D N) (H.secondActive d M N) :=
  ⟨(h.mixed_pass hi ht hn hd).after,h.second_participants hi ht hn hd,
    fun _ hr ha => Nat.le_trans (h.mixed_cap hi ht hn hd hr ha).2.2.1 (by decide)⟩

theorem mixed_added (hr : r ∈ H.mixed d M D N)
    (he : ∀ v ∈ H.book d, r.top ≠ v.top) : Strata.excess (H.market d M) r.top ≤ ξ := by
  obtain ⟨q,hq,hv⟩ := (h.mixed_pass hi ht hn hd).source.mp hr
  have ha : H.secondActive d M N r.top=true := by
    rw [h.mixed_flag hi ht hn hd hq hv];simp [he q hq]
  exact Rat.le_trans ((h.second_participants hi ht hn hd).top _ hr ha) kappa_xi

theorem second_rounds (hy : ∀ j, j < 48 → I.Tested s.y (H.roundRows d M D N j))
    (hc : ∀ j, j < 48 → F ≤ C+H.roundCost d M D N j) :
    H.SecondPass d M (H.mixed d M D N) (H.secondActive d M N) N s W C F :=
  ⟨fun _ hj => ⟨h,h.small_start hi ht hn hd,h.mixed_input hi ht hn hd,hj,hy _ hj,hn⟩,hc⟩

theorem prepared (hy : ∀ j, j < 48 → I.Tested s.y (H.roundRows d M D N j))
    (hl : F ≤ C+H.largeBill d M D) (hf : F ≤ C+H.firstCost d M N)
    (hc : ∀ j, j < 48 → F ≤ C+H.roundCost d M D N j) :
    H.Prepared d M (H.preparedBook d M D N) (H.ordinaryFlag d M D N) W :=
  (h.second_rounds hi ht hn hd hy hc).prepare (h.second_waiting hi ht hn hd hl hf)
    (h.mixed_pass hi ht hn hd).base_eq (fun _ hr => h.mixed_added hi ht hn hd hr)

#print axioms prepared

end Arena
end ConstrainedForest.Instance.TrailSystem

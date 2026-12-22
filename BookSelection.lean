import VisibleLinks
/-! The algorithm's prefix determines exactly the same choices as
the full list of links. This identity is used only for the analysis. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def detachments (N : PairSolver I) (q : Branch I.n) :=
  H.releases d M (H.largeLinks d M N) q N
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

theorem positions_congr {ys : List (Link I)} (he : attached xs q = attached ys q)
    (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (N : PairSolver I) :
    H.positions d M xs q N = H.positions d M ys q N := by
  have hb : H.blocked d M xs q = H.blocked d M ys q := by
    funext A; rw [blocked,he]; rfl
  simp only [positions,pairing,matchable,unmarked,hb]

theorem releases_congr {ys : List (Link I)}
    (he : H.positions d M xs q N = H.positions d M ys q N) :
    H.releases d M xs q N = H.releases d M ys q N := by
  have hs : H.soundSlot d M xs q N = H.soundSlot d M ys q N := by
    funext P; simp only [soundSlot,slotTree,skeleton,he]
  simp only [releases,bestPieces,leafPieces,selectedLeaves,pointing,matchedLeaves,runPieces,
    runs,runSlots,midway,hs,twoSided,slotTree,skeleton,he]
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

theorem large_fixed :
    H.largeSelection d M N q = H.largeChoice d M (H.largeLinks d M N) q N := by
  have he := positions_congr (h.visible_attachments hm hq hn) H d M N
  change H.spliceForest d M q (H.releases d M (H.prefixAt d M N q) q N) = _
  rw [releases_congr he]; rfl

theorem forest_selection :
    H.LocalForest d M q (H.detachments d M N q) (H.largeSelection d M N q) := by
  rw [h.large_fixed hm hq hn]
  exact h.local_forest hm hq hn _

theorem release_selection :
    H.ReleasePlan d M (H.largeLinks d M N) q (H.detachments d M N q) :=
  h.release_plan hm hq hn _
end Placed
end ConstrainedForest.Instance.TrailSystem

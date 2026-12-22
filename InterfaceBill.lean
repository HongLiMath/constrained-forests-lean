import UnionHits
/-! Only cheap links with both ends on this path enter the interface
bill. The cost of either side of a complementary split is the same. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def track (W : Strand I) := (H.cheapLocal d M q).filter
  (fun i => both (unite W.flatten) i.src i.dst)
def widthOn (W : Strand I) (X : I.Cut) := rs (H.track d M q W)
  (fun i => i.rate H * ind (i.across X))
def gapFee (W : Strand I) (U : Position I) := H.widthOn d M q W (unite U)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

theorem on_track : e ∈ H.track d M q W ↔
    e ∈ H.cheapLocal d M q ∧ both (unite W.flatten) e.src e.dst = true := List.mem_filter

theorem Placed.track_nn (h : H.Placed d y) (hm : H.Ready M) (q : Branch I.n)
    (W : Strand I) : Nonnegative (H.track d M q W) (Link.rate H) :=
  fun _ he => h.cheap_nn hm q _ (on_track.mp he).1

theorem Placed.width_le (h : H.Placed d y) (hm : H.Ready M) (q : Branch I.n)
    (W : Strand I) (A : I.Cut) : H.widthOn d M q W A ≤ H.cheapDegree d M q A :=
  rs_restrict _ (fun _ hi => Rat.mul_nonneg (h.cheap_nn hm q _ hi) (ind_nonneg _))

theorem sides_equal (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
    (h : W.flatten = U++V) (hd : disj (unite U) (unite V)) :
    H.gapFee d M q W U = H.gapFee d M q W V := by
  unfold gapFee widthOn
  apply rs_congr
  intro i hi
  have ht := (on_track.mp hi).2
  rw [h] at ht
  rw [Link.both_sides ht hd]

theorem flip_fee {X : I.Cut} (hn : Nonnegative (H.track d M q W) (Link.rate H))
    (hd : disj X A) (ht : ∀ i ∈ H.track d M q W, i.across X = true → i.across A = true) :
    H.widthOn d M q W X + H.widthOn d M q W (cup X A) ≤ H.widthOn d M q W A := by
  rw [widthOn,widthOn,widthOn,← rs_add]
  apply rs_mono
  intro i hi
  have h1 := up_disj (I:=I) hd i.src
  have h2 := up_disj (I:=I) hd i.dst
  have h3 := ht _ hi
  have he : up (cup X A) = cup (up X) (up A) := by funext v; cases v <;> rfl
  rw [← Rat.mul_add]
  apply Rat.mul_le_mul_of_nonneg_left _ (hn _ hi)
  unfold Link.across at h3 ⊢
  rw [he]
  unfold cup
  cases h4 : up X i.src <;> cases h5 : up X i.dst <;>
    cases h6 : up A i.src <;> cases h7 : up A i.dst <;>
    first | decide +kernel | grind
end ConstrainedForest.Instance.TrailSystem

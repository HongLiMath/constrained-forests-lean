import GreenMember
import DiscountTrial
import InitialMergers
/-! Real, finite lists of trials and row tests for the hierarchy construction. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Off Kruskal Strata TrailSystem
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I)
    (cut : I.PinCut) (r : SplitOne) (D : PairSolver I) (N : Decomposer (Link I))

def firstTry :=
  let H := w.trails v cut r
  let d := w.nowD v
  w.discountTrial v M cut r (H.firstRegions d M) (H.firstSources d M N)

def roundTry (j : Nat) :=
  let H := w.trails v cut r
  let d := w.nowD v
  let L := H.mixed d M D N
  let a := H.secondActive d M N
  w.discountTrial v M cut r (H.secondRegions d M L a j) (H.secondSources d M L a N j)

def prepTrials := (w.space v).tests ++ (w.largeTrial v M cut r D ::
  w.firstTry v M cut r N :: (List.range 48).map (w.roundTry v M cut r D N))

def prepRows :=
  let H := w.trails v cut r
  let d := w.nowD v
  H.conflictPass d M (H.book d) ++ (H.firstRows d M ++
    (List.range 48).flatMap (H.roundRows d M D N))

variable {w v M cut r D N} {b : I.Batch}

structure IncludesPrep (w : I.Site) (v : I.Vertex) (M : Engine I) (cut : I.PinCut)
    (r : SplitOne) (D : PairSolver I) (N : Decomposer (Link I)) (b : I.Batch) : Prop where
  trials : ∀ f ∈ w.prepTrials v M cut r D N, f ∈ b.trials
  rows : ∀ t ∈ w.prepRows v M cut r D N, t ∈ b.rows

namespace IncludesPrep
variable (u : w.IncludesPrep v M cut r D N b)
include u

theorem listed : w.Listed v b := fun _ hf => u.trials _ (List.mem_append.mpr (.inl hf))

theorem large : w.largeTrial v M cut r D ∈ b.trials :=
  u.trials _ (List.mem_append.mpr (.inr (.head _)))

theorem first : w.firstTry v M cut r N ∈ b.trials :=
  u.trials _ (List.mem_append.mpr (.inr (.tail _ (.head _))))

theorem stable {j : Nat} (hj : j < 48) : w.roundTry v M cut r D N j ∈ b.trials :=
  u.trials _ (List.mem_append.mpr (.inr (.tail _ (.tail _
    (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)))))

theorem tests (h : w.Focus v b) : I.Tested w.y (w.prepRows v M cut r D N) :=
  fun _ ht => h.pass _ (u.rows _ ht)
end IncludesPrep
end ConstrainedForest.Instance.Site

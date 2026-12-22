import FocusedContradiction
/-! Finite comparison candidates of the fixed tree. All purchases are expanded before the admissibility and cost tests. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Off Kruskal BSet Strata FG TrailSystem TrailSystem.Trades
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I)
    (cut : I.PinCut) (r : SplitOne) (D : PairSolver I) (N : Decomposer (Link I))
    (E₀ : CircuitFinder) (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (j : Nat)

def priceMenu :=
  let H := w.trails v cut r
  let d := w.nowD v
  let test := w.offerGraph v M cut r
  test (H.twinZeros d M L a S) :: test (H.binaryTrial d M L a S) ::
  TrailSystem.levels.flatMap fun j =>
    [test (H.regionTrial d M L a j S E₀),
     test (H.diffuseTrial d M L a N j),
     test (H.exceptionTrial d M L a j S)]

def purchaseMenu :=
  let H := w.trails v cut r
  let d := w.nowD v
  TrailSystem.levels.flatMap fun j =>
    let A := H.rootMoves d M L a j S
    let B := H.farMoves d M L a j S
    let g := A.fix (frequency j)
    let f := B.fix (frequency j)
    [w.offerBoth v M cut r (oldPart H d M L a S A g) (A.paid g),
     w.offerBoth v M cut r (oldPart H d M L a S B f) (B.paid f)]

def testMenu :=
  let H := w.trails v cut r
  let d := w.nowD v
  H.inkRows d M ++ TrailSystem.levels.flatMap (fun j => H.shortRows d M L a j S)

variable {w v M cut r D N E₀ L a S j} {b : I.Batch} {G T : Graph I.Vertex}

theorem from_batch (h : w.Focus v b) (hg : w.offerGraph v M cut r G ∈ b.trials) :
    (w.trails v cut r).Compared (w.nowD v) (w.pre v) (w.incumbent v b) G :=
  fun hs hf => h.compare_graph hs hf hg

theorem menu_compared (h : w.Focus v b)
    (hu : InSet b.trials (w.priceMenu v M cut r N E₀ L a S)) :
    (w.trails v cut r).BaseComparisons (w.nowD v) M L a N S (w.pre v) (w.incumbent v b) E₀ := by
  refine ⟨from_batch h (hu _ (.head _)),from_batch h (hu _ (.tail _ (.head _))),?_,?_,?_⟩
  · intro j hj
    exact from_batch h (hu _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨j,hj,.head _⟩))))
  · intro j hj
    exact from_batch h (hu _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨j,hj,.tail _ (.head _)⟩))))
  intro j hj
  exact from_batch h (hu _ (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨j,hj,.tail _ (.tail _ (.head _))⟩))))
end ConstrainedForest.Instance.Site

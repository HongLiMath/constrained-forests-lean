import StripBatch
/-! External routines and independent mathematical results used by the algorithm. The choice of a root in each strip is internal. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet Off FG Kruskal Planar TrailSystem

structure Subroutines where
  trees : CutTrees
  cuts : MinCutSolver
  split : SplitOne
  search : (n : Nat) → CutSolver (Node n)
  pinned : (I : Instance) → CutSolver (Pin I)
  cover : (n : Nat) → PairLP n
  matchPairs : (I : Instance) → PairSolver I
  recover : (I : Instance) → Decomposer (Link I)
  circuit : CircuitFinder

namespace Subroutines
variable (R : Subroutines)

structure External : Prop where
  minCut : MinimumCut R.cuts
  cutTree : GomoryHu R.trees
  splitOff : Mader R.split
  nodeMin : ∀ n, MinSource (R.search n)
  pinMin : ∀ I, MinSource (R.pinned I)
  duality : ∀ n, StrongDuality (R.cover n)
  matching : ∀ I, Matching.Edmonds (R.matchPairs I)
  recovery : ∀ I, ConvexRecovery (R.recover I)
  euler : Hierholzer R.circuit
  nearCuts : Near.BenczurGoemans
  geometry : ∃ π, Arrangement π ∧ OneSum π ∧ KPR π
  rectangles : Rect.Asinowski

def engine (I : Instance) (w : I.Site) (v : I.Vertex) : Engine I :=
  ⟨R.search I.n,⟨R.pinned I,R.cover I.n⟩,
    ((List.finRange I.n).find? (w.localTerm v)).getD v⟩

def strip : StripRule := fun I w v =>
  w.stripBatch v (R.engine I w v) (R.cuts I w.y) R.split (R.matchPairs I) (R.recover I) R.circuit

variable {R} (hr : R.External) {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch}
include hr

theorem External.ready (h : w.Focus v b) :
    (w.trails v (R.cuts I w.y) R.split).Ready (R.engine I w v) := by
  refine ⟨hr.nodeMin _,⟨hr.pinMin _,hr.duality _,hr.geometry⟩,hr.nearCuts,?_⟩
  change w.localTerm v (((List.finRange I.n).find? (w.localTerm v)).getD v)=true
  cases he : (List.finRange I.n).find? (w.localTerm v) with
  | some x => exact List.find?_some he
  | none =>
    obtain ⟨x,_,hx,_⟩ := h.pair
    exact False.elim (List.find?_eq_none.mp he _ (mem_all x) hx)

theorem External.excludes (I : Instance) (w : I.Site) (v : I.Vertex) :
    ¬w.Focus v (R.strip I w v) := by
  intro h
  exact Site.batch_no_focus (hr.minCut I w.y h.toGood.nonneg) hr.splitOff (hr.ready h)
    (hr.recovery I) (hr.matching I) hr.rectangles hr.euler h

theorem External.strips : StripGoal R.strip :=
  fun I w v h => False.elim (hr.excludes I w v h)

end Subroutines
end ConstrainedForest.Instance

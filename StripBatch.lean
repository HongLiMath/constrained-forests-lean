import GeneratedChecks
/-! Build the full strip batch and verify directly that it cannot be the positive strip witnessing failure. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Off Kruskal BSet Strata FG TrailSystem TrailSystem.Trades
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I)
    (cut : I.PinCut) (r : SplitOne) (D : PairSolver I) (N : Decomposer (Link I))
    (E₀ : CircuitFinder) (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (j : Nat)

def stripBatch : I.Batch :=
  let H := w.trails v cut r
  let d := w.nowD v
  let L := H.preparedBook d M D N
  let a := H.ordinaryFlag d M D N
  let S := H.chooseTree d M L a N
  ⟨w.prepTrials v M cut r D N ++
    (w.priceMenu v M cut r N E₀ L a S ++ w.purchaseMenu v M cut r L a S),
    w.prepRows v M cut r D N ++ w.testMenu v M cut r L a S⟩

variable {w v M cut r D N E₀ L a S j} {b : I.Batch} {G T : Graph I.Vertex}

theorem batch_includes :
    w.IncludesPrep v M cut r D N (w.stripBatch v M cut r D N E₀) :=
  ⟨fun _ hh => List.mem_append.mpr (.inl hh),fun _ hh => List.mem_append.mpr (.inl hh)⟩

theorem batch_no_focus (hm : I.MinPins w.y cut) (hs : Off.Mader r)
    (ht : (w.trails v cut r).Ready M) (hn : ConvexRecovery N) (hd : Matching.Edmonds D)
    (ha : Rect.Asinowski) (he : Hierholzer E₀) :
    ¬w.Focus v (w.stripBatch v M cut r D N E₀) := by
  intro h
  apply h.menus hm hs ht hn hd ha he batch_includes
  exact ⟨fun _ hh => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hh))),
    fun _ hh => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hh))),
    fun _ hh => List.mem_append.mpr (.inr hh)⟩
end ConstrainedForest.Instance.Site

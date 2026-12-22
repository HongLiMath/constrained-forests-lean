import CandidateMenu
/-! Generate the short-packing tests and the exchange candidates once the tree is fixed. Both comparison hypotheses follow from membership. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Off Kruskal BSet Strata FG TrailSystem TrailSystem.Trades
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I)
    (cut : I.PinCut) (r : SplitOne) (D : PairSolver I) (N : Decomposer (Link I))
    (E₀ : CircuitFinder) (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (j : Nat)

variable {w v M cut r D N E₀ L a S j} {b : I.Batch} {G T : Graph I.Vertex}

theorem checked_exchanges (h : w.Focus v b) (hm : I.MinPins w.y cut)
    (hu : InSet b.trials (w.purchaseMenu v M cut r L a S))
    (hy : I.Tested w.y (w.testMenu v M cut r L a S)) :
    (w.trails v cut r).ExchangeChecks (w.nowD v) M L a S w (w.pre v) (w.incumbent v b) := by
  constructor
  · intro j hj
    exact hy.sub (fun _ hr => List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j,hj,hr⟩)))
  · intro j hj
    exact h.assessed hm (hu _ (List.mem_flatMap.mpr ⟨j,hj,.head _⟩))
  intro j hj
  exact h.assessed hm (hu _ (List.mem_flatMap.mpr ⟨j,hj,.tail _ (.head _)⟩))

theorem Focus.menus (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Mader r)
    (ht : (w.trails v cut r).Ready M) (hn : ConvexRecovery N) (hd : Matching.Edmonds D)
    (ha : Rect.Asinowski) (he : Hierholzer E₀)
    (hu : w.IncludesPrep v M cut r D N b)
    (hp : let H := w.trails v cut r
          let d := w.nowD v
          let L := H.preparedBook d M D N
          let a := H.ordinaryFlag d M D N
          let S := H.chooseTree d M L a N
          InSet b.trials (w.priceMenu v M cut r N E₀ L a S) ∧
          InSet b.trials (w.purchaseMenu v M cut r L a S) ∧
          InSet b.rows (w.testMenu v M cut r L a S)) : False := by
  obtain ⟨hp,hq,hy⟩ := hp
  have hh := (show I.Tested w.y b.rows from h.pass).sub hy
  exact h.no_focus hm hs ht hn ha he (h.initial hm hs ht hu) hu.listed
    (h.preparation hm hs ht hu hn hd) (menu_compared h hp) (checked_exchanges h hm hq hh)
    (hh.sub fun _ hz => List.mem_append.mpr (.inl hz))
end ConstrainedForest.Instance.Site

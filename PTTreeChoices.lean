import PTSelected
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The preorder scan is evaluated with a prefix of prior links. One iteration can only return occurrences from the eligible local graph. -/
open Instance.TrailSystem Kruskal Off BSet Strata FG

noncomputable abbrev kSystem := Shape.ConstrainedForest.Instance.TrailSystem
noncomputable abbrev kEngine := Shape.ConstrainedForest.Instance.TrailSystem.Engine
noncomputable abbrev kMatcher {X : Scope} {A B : X.dom → Type} (K : Kind X A) (L : Kind X B) :=
  K.seq.arr (L.seq.arr ((K.arr (L.arr (kBool X))).arr K.seq))
noncomputable abbrev kChoice (X : Scope) (I : X.dom → Instance) :=
  (kBranch X (fun i => (I i).n)).arr (kLink X I).seq

theorem previousLinksCost (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (H : ∀ i, (I i).TrailSystem) (hh : Ok (kSystem X I) H)
    (d : ∀ i, Table (I i).n) (hd : Ok (kMetric X (fun i => (I i).n)) d)
    (M : ∀ i, Engine (I i)) (hm : Ok (kEngine X I) M)
    (N : ∀ i, PairSolver (I i)) (hn : Ok (kMatcher (kLink X I) (kCut X I)) N) :
    Ok (kChoice X I) (fun i => (H i).largeSelection (d i) (M i) (N i)) := by
  let n := fun i => (I i).n
  let L := kLink X I
  let B := kBranch X n
  let step := fun i => (H i).selectAt (d i) (M i) (N i)
  let cap := fun i => linkCap (H i) (d i) (M i)
  let pool := fun i => (H i).allowed (d i) (M i)
  have hs : Ok (L.seq.arr (B.arr L.seq)) step := by
    apply Ok.lam2
    intro Y f t ht q hq
    exact Rules.ConstrainedForest.Instance.TrailSystem.selectAt Y _ (hi.weaken f)
      _ (hh.weaken f) (fun i => d (f i)) (hd.weaken f) _ (hm.weaken f)
      (fun i => N (f i)) (hn.weaken f) t ht q hq
  have hc : Ok (B.arr (kNat X)) cap := by
    intro Y f q hq
    exact Rules.ConstrainedForest.PT.linkCap Y _ (hi.weaken f) _ (hh.weaken f)
      (fun i => d (f i)) (hd.weaken f) _ (hm.weaken f) q hq
  have hp : Ok (B.arr L.seq) pool := by
    intro Y f q hq
    exact Rules.ConstrainedForest.Instance.TrailSystem.allowed Y _ (hi.weaken f)
      _ (hh.weaken f) (fun i => d (f i)) (hd.weaken f) _ (hm.weaken f) q hq
  have hb := Rules.ConstrainedForest.Instance.TrailSystem.book X I hi H hh d @hd
  intro Y f q hq
  have hv := HistoryScan.cost (n:=fun i => n (f i)) (step:=fun i => step (f i))
    (b:=fun i => cap (f i)) (a:=fun i => pool (f i))
    ((Storage.ConstrainedForest.Instance.TrailSystem.Link X I hi).pre f)
    ((show WI X n from hi.1).pull f) (hb.weaken f) hq (hs.weaken f) (hc.weaken f) (hp.weaken f)
    (fun i => selection_size (H (f i)) (d (f i)) (M (f i)) (N (f i)))
  exact hs f _ hv (Map.ident _) _ hq

abbrev Rules.ConstrainedForest.Instance.TrailSystem.largeSelection := previousLinksCost
pt_derive Instance.TrailSystem.largeLinks
pt_derive Instance.TrailSystem.combined
pt_derive Instance.TrailSystem.combinedBook
end ConstrainedForest.PT

import PTSplitType
import PTPrincipal
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The total number of original edge marks is invariant under admissible splits. This bounds storage for a list of paths, even when individual paths become longer. -/
open Off BSet
namespace Cable
theorem perEdge {n m : Nat} (G : Net n m) (e : Wire n m) (he : e ∈ G) :
    e.marks.length ≤ mass G := by
  induction G with
  | nil => contradiction
  | cons x G ih =>
    have hh : mass (x::G) = x.marks.length+mass G := by simp [mass]
    rw [hh]
    rcases List.mem_cons.mp he with rfl|he
    · exact Nat.le_add_right ..
    exact Nat.le_trans (ih he) (Nat.le_add_left ..)

theorem cost {X : Scope} {n m : X.dom → Nat} (hn : WI X n) (hm : WI X m)
    {s : X.dom → SplitOne} (hs : Ok (kSplit X) s)
    {T : ∀ i, BSet (Node (n i))} (ht : Ok ((kNode X n).arr (kBool X)) T)
    {G : ∀ i, Net (n i) (m i)} (hg : Ok (kNet X n m) G) (he : ∀ i, Euler (G i)) :
    Ok (kNet X n m) (fun i => Off.run (@s i) (T i) (G i)) := by
  have hl := Rules.ConstrainedForest.PT.Cable.mass X n hn m hm G hg
  have hv := (Fits.fin hn).on.opt
  have ha := (Fits.fin hm).on.seq (.of_read hl)
  have hb := (hv.pair (hv.pair ha)).field (B:=fun i => Wire (n i) (m i))
    (fun _ p => (p.src,p.dst,p.marks)) (by intro i x y h; cases x; cases y; simp_all)
  have hc := hb.seq (.of_read hg.length)
  let next := fun i => advance (m:=m i) (s i) (T i)
  have hd : Ok ((kNet X n m).arr (kNet X n m)) next := by
    intro Y f H hh
    exact Rules.ConstrainedForest.PT.Cable.advance Y _ (hn.pull f) _ (hm.pull f)
      (fun i => @s (f i) (n (f i)) (m (f i))) (hs.2 f _ _ (hn.pull f) (hm.pull f))
      (fun i => T (f i)) (ht.weaken f) H hh
  apply Ok.congr _ (fun i => eq_iter (@s i) (T i) (G i) (G i).length)
  refine Trace.stateCost (next:=next) hc hg hg.length @hd ?_
  intro i j _
  obtain ⟨_,h1,h2⟩ := bound (hs.1 i) (T i) (G i) (he i) j
  refine ⟨h1,?_⟩
  intro p h
  exact ⟨by simp,by simp,Nat.le_trans (perEdge _ p h) (Nat.le_of_eq h2),by simp⟩
end Cable

noncomputable abbrev kSite := Shape.ConstrainedForest.Instance.Site
noncomputable abbrev kPinCut (X : Scope) (I : X.dom → Instance) :=
  (kCut X I).arr ((kCut X I).arr (kCut X I))

theorem trailsCost (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (w : ∀ i, (I i).Site) (hw : Ok (kSite X I) w)
    (v : ∀ i, (I i).Vertex) (hv : Ok (kIdx X I) v)
    (c : ∀ i, (I i).PinCut) (hc : Ok (kPinCut X I) c)
    (s : X.dom → SplitOne) (hs : Ok (kSplit X) s) :
    Ok (kSystem X I) (fun i => (w i).trails (v i) (c i) (@s i)) := by
  let P := fun i => (w i).localTerm (v i)
  let K := fun i => (w i).core (v i) (c i)
  have hp : Ok (kCut X I) P := Rules.ConstrainedForest.Instance.Site.localTerm X I hi w hw v hv
  have hk : Ok (kCut X I) K := Rules.ConstrainedForest.Instance.Site.core X I hi w hw v hv c @hc
  have hm : Ok ((kNode X (fun i => (I i).n)).arr (kBool X)) (fun i => marked (P i)) := by
    intro Y f x hx
    exact (Rules.ConstrainedForest.Off.marked X _ hi.1 P @hp) f x hx
  have hg := Rules.ConstrainedForest.Instance.copyGraph X I hi K @hk (fun i => (w i).y) hw.1
  exact ⟨@hp,@hk,Cable.cost (s:=s) (T:=fun i => marked (P i)) hi.1 hi.2.1 hs @hm hg
    (fun i => (I i).graph_euler _ _)⟩

abbrev Rules.ConstrainedForest.Instance.Site.trails := trailsCost
end ConstrainedForest.PT

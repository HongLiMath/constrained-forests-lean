import PTPaths
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
set_option maxHeartbeats 0
set_option Elab.async false
/-! Storage invariants for folds over arbitrary collections. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

variable {s : ∀ i, List (A i)} {z : ∀ i, B i} {P : ∀ i, B i → Prop}
theorem FitsOn.foldl {f : ∀ i, B i → A i → B i}
    (hc : FitsOn L P) (h : Ok K.seq s) (hz : Ok L z) (hf : Ok (L.arr (K.arr L)) f)
    (hl : ∀ i u v, s i = u++v → P i (u.foldl (f i) (z i))) :
    Ok L (fun i => (s i).foldl (f i) (z i)) := by
  obtain ⟨c,b,hb,hs⟩ := hc
  exact Ok.foldl c hb (fun i u v e => hs i _ (hl i u v e)) h hz @hf

theorem FitsOn.foldr {f : ∀ i, A i → B i → B i}
    (hc : FitsOn L P) (h : Ok K.seq s) (hz : Ok L z) (hf : Ok (K.arr (L.arr L)) f)
    (hl : ∀ i u v, s i = u++v → P i (v.foldr (f i) (z i))) :
    Ok L (fun i => (s i).foldr (f i) (z i)) := by
  obtain ⟨c,b,hb,hs⟩ := hc
  exact Ok.foldr c hb (fun i u v e => hs i _ (hl i u v e)) h hz @hf

pt_derive _root_.ConstrainedForest.Instance.TrailSystem.requests
pt_derive _root_.ConstrainedForest.Cuts.fails
pt_derive _root_.ConstrainedForest.Cuts.pivot
pt_derive _root_.ConstrainedForest.Cuts.side
pt_derive _root_.ConstrainedForest.Cuts.firstSide
pt_derive _root_.ConstrainedForest.Cuts.otherSide
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.splitLabel
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.allWings
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.pole
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.midLane
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.twin
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.zeroWing
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.zeroFee
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.twinZeros
pt_derive _root_.ConstrainedForest.Restore.byColor
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.colorGraph
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.cleanBlock
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.aim
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.aimBit
pt_derive _root_.ConstrainedForest.FG.shoreMenu
pt_derive _root_.ConstrainedForest.FG.bridges
pt_derive _root_.ConstrainedForest.FG.secure
pt_derive _root_.ConstrainedForest.Instance.TrailSystem.offPiece
end ConstrainedForest.PT

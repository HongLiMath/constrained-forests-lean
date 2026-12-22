import PTStorage
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
noncomputable section
open Instance.TrailSystem

abbrev kPin := Shape.ConstrainedForest.Instance.TrailSystem.Pin
abbrev kLink := Shape.ConstrainedForest.Instance.TrailSystem.Link
abbrev kAction := Shape.ConstrainedForest.Instance.Action
def cTrail (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Codec (kTrail X I) :=
  Storage.ConstrainedForest.Off.Wire X _ hi.1 _ hi.2.1

def cLeg (X : Scope) (I : X.dom → Instance) : Codec (kLeg X I) :=
  Storage.ConstrainedForest.Leg X _ _ (Codec.fin X _)

def Storage.ConstrainedForest.Instance.TrailSystem.Pin (X : Scope) (I : X.dom → Instance)
    (hi : Ok (kInst X) I) : Codec (kPin X I) :=
  ((Codec.fin X (fun i => (I i).n)).sum ((cTrail X I hi).pair
    ((cLeg X I).pair ((Codec.rat X).pair (Codec.rat X))))).through
    (B:=fun i => _root_.ConstrainedForest.Instance.TrailSystem.Pin (I i)) (fun _ => pinCode) (by intro i a b h; cases a <;> cases b <;> simp_all [pinCode])

def Storage.ConstrainedForest.Instance.TrailSystem.Link (X : Scope) (I : X.dom → Instance)
    (hi : Ok (kInst X) I) : Codec (kLink X I) :=
  let d := Codec.fin X (fun i => (I i).n)
  ((cTrail X I hi).sum ((cLeg X I).sum (d.sum (d.pair d)))).through
    (B:=fun i => _root_.ConstrainedForest.Instance.TrailSystem.Link (I i)) (fun _ => linkCode) (by intro i a b h; cases a <;> cases b <;> simp_all [linkCode])

theorem Rules.ConstrainedForest.Instance.TrailSystem.Pin.site (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (v : ∀ i, (I i).Vertex) (hv : Ok (kIdx X I) v) :
    Ok (Shape.ConstrainedForest.Instance.TrailSystem.Pin X I) (fun i => @_root_.ConstrainedForest.Instance.TrailSystem.Pin.site (I i) (v i)) :=
  (Ok.inl ((kTrail X I).pair ((kLeg X I).pair ((kRat X).pair (kRat X)))) hv)

theorem Rules.ConstrainedForest.Instance.TrailSystem.Pin.mid (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (p : ∀ i, Trail (I i)) (hp : Ok (kTrail X I) p)
    (q : ∀ i, Leg (I i).Vertex) (hq : Ok (kLeg X I) q)
    (t : X.dom → Rat) (ht : Ok (kRat X) t)
    (u : X.dom → Rat) (hu : Ok (kRat X) u) :
    Ok (Shape.ConstrainedForest.Instance.TrailSystem.Pin X I) (fun i => @_root_.ConstrainedForest.Instance.TrailSystem.Pin.mid (I i) (p i) (q i) (t i) (u i)) :=
  (Ok.inr (kIdx X I) (Ok.mk hp (Ok.mk hq (Ok.mk ht hu))))

theorem Rules.ConstrainedForest.Instance.TrailSystem.Link.path (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (p : ∀ i, Trail (I i)) (hp : Ok (kTrail X I) p) :
    Ok (Shape.ConstrainedForest.Instance.TrailSystem.Link X I) (fun i => @_root_.ConstrainedForest.Instance.TrailSystem.Link.path (I i) (p i)) :=
  (Ok.inl ((kLeg X I).sum ((kIdx X I).sum ((kIdx X I).pair (kIdx X I)))) hp)

theorem Rules.ConstrainedForest.Instance.TrailSystem.Link.table (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (q : ∀ i, Leg (I i).Vertex) (hq : Ok (kLeg X I) q) :
    Ok (Shape.ConstrainedForest.Instance.TrailSystem.Link X I) (fun i => @_root_.ConstrainedForest.Instance.TrailSystem.Link.table (I i) (q i)) :=
  (Ok.inr (kTrail X I) (Ok.inl ((kIdx X I).sum ((kIdx X I).pair (kIdx X I))) hq))

theorem Rules.ConstrainedForest.Instance.TrailSystem.Link.access (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (v : ∀ i, (I i).Vertex) (hv : Ok (kIdx X I) v) :
    Ok (Shape.ConstrainedForest.Instance.TrailSystem.Link X I) (fun i => @_root_.ConstrainedForest.Instance.TrailSystem.Link.access (I i) (v i)) :=
  (Ok.inr (kTrail X I) (Ok.inr (kLeg X I) (Ok.inl ((kIdx X I).pair (kIdx X I)) hv)))

theorem Rules.ConstrainedForest.Instance.TrailSystem.Link.reserve (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (v : ∀ i, (I i).Vertex) (hv : Ok (kIdx X I) v)
    (w : ∀ i, (I i).Vertex) (hw : Ok (kIdx X I) w) :
    Ok (Shape.ConstrainedForest.Instance.TrailSystem.Link X I) (fun i => @_root_.ConstrainedForest.Instance.TrailSystem.Link.reserve (I i) (v i) (w i)) :=
  (Ok.inr (kTrail X I) (Ok.inr (kLeg X I) (Ok.inr (kIdx X I) (Ok.mk hv hw))))

theorem Rules.ConstrainedForest.Instance.Action.merge (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (f : ∀ i, (I i).Plan) (hf : Ok (Shape.ConstrainedForest.Instance.Plan X I) f) :
    Ok (Shape.ConstrainedForest.Instance.Action X I) (fun i => @_root_.ConstrainedForest.Instance.Action.merge (I i) (f i)) :=
  (Ok.inr (Shape.ConstrainedForest.Instance.Row X I) hf)

theorem Rules.ConstrainedForest.Instance.Action.separate (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I)
    (r : ∀ i, (I i).Row) (hr : Ok (Shape.ConstrainedForest.Instance.Row X I) r) :
    Ok (Shape.ConstrainedForest.Instance.Action X I) (fun i => @_root_.ConstrainedForest.Instance.Action.separate (I i) (r i)) :=
  (Ok.inl (Shape.ConstrainedForest.Instance.Plan X I) hr)

end
end ConstrainedForest.PT

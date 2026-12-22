import PTChoices
import PTLogic
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
noncomputable section
def cMask (X : Scope) (n : X.dom → Nat) (hn : WI X n) : Codec (kMask X n) :=
  (Codec.bool X).fn hn

def Storage.ConstrainedForest.Leg (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K) :
    Codec (Shape.ConstrainedForest.Leg X A K) :=
  ((c).pair ((c).pair (Codec.rat X))).through (B:=fun i => _root_.ConstrainedForest.Leg (A i)) (fun _ x => (x.x,x.y,x.len)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Outcome (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K) :
    Codec (Shape.ConstrainedForest.Outcome X A K) :=
  ((Codec.rat X).pair (c)).through (B:=fun i => _root_.ConstrainedForest.Outcome (A i)) (fun _ x => (x.prob,x.val)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Strata.Branch (X : Scope) (n : X.dom → Nat) (hn : WI X n) :
    Codec (Shape.ConstrainedForest.Strata.Branch X n) :=
  ((cMask X n hn).pair (((cMask X n hn).seq).pair (Codec.rat X))).through (B:=fun i => _root_.ConstrainedForest.Strata.Branch (n i)) (fun _ x => (x.top,x.kids,x.p)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Strata.Rise (X : Scope) (n : X.dom → Nat) (hn : WI X n) :
    Codec (Shape.ConstrainedForest.Strata.Rise X n) :=
  ((Storage.ConstrainedForest.Strata.Branch X n hn).pair (cMask X n hn)).through (B:=fun i => _root_.ConstrainedForest.Strata.Rise (n i)) (fun _ x => (x.parent,x.child)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Off.Wire (X : Scope) (n : X.dom → Nat) (_hn : WI X n) (m : X.dom → Nat) (_hm : WI X m) :
    Codec (Shape.ConstrainedForest.Off.Wire X n m) :=
  (((Codec.fin X n).opt).pair (((Codec.fin X n).opt).pair ((Codec.fin X m).seq))).through (B:=fun i => _root_.ConstrainedForest.Off.Wire (n i) (m i)) (fun _ x => (x.src,x.dst,x.marks)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Off.Pairing (X : Scope) (n : X.dom → Nat) (hn : WI X n) (m : X.dom → Nat) (hm : WI X m) :
    Codec (Shape.ConstrainedForest.Off.Pairing X n m) :=
  ((Storage.ConstrainedForest.Off.Wire X n hn m hm).pair ((Storage.ConstrainedForest.Off.Wire X n hn m hm).pair ((Storage.ConstrainedForest.Off.Wire X n hn m hm).seq))).through (B:=fun i => _root_.ConstrainedForest.Off.Pairing (n i) (m i)) (fun _ x => (x.u,x.v,x.rest)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Slice (X : Scope) :
    Codec (Shape.ConstrainedForest.Slice X) :=
  ((Codec.rat X).pair (Codec.rat X)).through (B:=fun _ => _root_.ConstrainedForest.Slice) (fun _ x => (x.x,x.width)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Rect.Box (X : Scope) :
    Codec (Shape.ConstrainedForest.Rect.Box X) :=
  ((Codec.nat X).pair ((Codec.nat X).pair (Codec.nat X))).through (B:=fun _ => _root_.ConstrainedForest.Rect.Box) (fun _ x => (x.left,x.right,x.top)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Strata.Hop (X : Scope) (n : X.dom → Nat) (_hn : WI X n) :
    Codec (Shape.ConstrainedForest.Strata.Hop X n) :=
  ((Codec.fin X n).pair ((Codec.fin X n).pair (Codec.fin X n))).through (B:=fun i => _root_.ConstrainedForest.Strata.Hop (n i)) (fun _ x => (x.first,x.via,x.last)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.EventState (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.EventState X I) :=
  ((cMask X _ hi.2.1).pair ((Codec.rat X).fn hi.2.1)).through (B:=fun i => _root_.ConstrainedForest.Instance.EventState (I i)) (fun _ x => (x.F,x.d)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.Event (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.Event X I) :=
  ((Storage.ConstrainedForest.Instance.EventState X I hi).pair (Codec.fin X (fun i => (I i).m))).through (B:=fun i => _root_.ConstrainedForest.Instance.Event (I i)) (fun _ x => (x.now,x.edge)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.Row (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.Row X I) :=
  (((Codec.nat X).fn hi.2.1).pair (Codec.nat X)).through (B:=fun i => _root_.ConstrainedForest.Instance.Row (I i)) (fun _ x => (x.coeff,x.rhs)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.Forest (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.Forest X I) :=
  (cMask X _ hi.2.1).through (B:=fun i => _root_.ConstrainedForest.Instance.Forest (I i)) (fun _ x => x.edges) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.Region (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.Region X I) :=
  ((cMask X _ hi.1).pair (Codec.fin X (fun i => (I i).n))).through (B:=fun i => _root_.ConstrainedForest.Instance.Region (I i)) (fun _ x => (x.U,x.a)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.TrailSystem (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.TrailSystem X I) :=
  ((cMask X _ hi.1).pair ((cMask X _ hi.1).pair ((Storage.ConstrainedForest.Off.Wire X _ hi.1 _ hi.2.1).seq))).through (B:=fun i => _root_.ConstrainedForest.Instance.TrailSystem (I i)) (fun _ x => (x.P,x.K,x.G)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.TrailSystem.Fork (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.TrailSystem.Fork X I) :=
  ((Codec.fin X (fun i => (I i).n)).pair ((Codec.fin X (fun i => (I i).n)).pair ((Codec.fin X (fun i => (I i).n)).pair ((Codec.fin X (fun i => (I i).n)).pair (Codec.fin X (fun i => (I i).n)))))).through (B:=fun i => _root_.ConstrainedForest.Instance.TrailSystem.Fork (I i)) (fun _ x => (x.hub,x.lp,x.ls,x.rp,x.rs')) (by
    intro i x y he
    cases x
    cases y
    simp_all)

def Storage.ConstrainedForest.Instance.TrailSystem.Bid (X : Scope) (I : X.dom → Instance) (_hi : Ok (kInst X) I) :
    Codec (Shape.ConstrainedForest.Instance.TrailSystem.Bid X I) :=
  (((Codec.fin X (fun i => (I i).n)).pair (Codec.fin X (fun i => (I i).n))).pair (Codec.rat X)).through (B:=fun i => _root_.ConstrainedForest.Instance.TrailSystem.Bid (I i)) (fun _ x => (x.edge,x.excess)) (by
    intro i x y he
    cases x
    cases y
    simp_all)

end
end ConstrainedForest.PT

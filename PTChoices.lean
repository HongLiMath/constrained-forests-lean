import PTStructures
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Dependent input fields and tagged alternatives for graph operations. -/
noncomputable section
open Instance.TrailSystem

abbrev kMask (X : Scope) (n : X.dom → Nat) := (kFin X n).arr (kBool X)
abbrev kIdx (X : Scope) (I : X.dom → Instance) := kFin X (fun i => (I i).n)
abbrev kEdges (X : Scope) (I : X.dom → Instance) := kMask X (fun i => (I i).m)
abbrev kEdge (X : Scope) (I : X.dom → Instance) := kFin X (fun i => (I i).m)
abbrev kPoint (X : Scope) (I : X.dom → Instance) := (kEdge X I).arr (kRat X)
abbrev kCut (X : Scope) (I : X.dom → Instance) := kMask X (fun i => (I i).n)
abbrev kTrail (X : Scope) (I : X.dom → Instance) :=
  Shape.ConstrainedForest.Off.Wire X (fun i => (I i).n) (fun i => (I i).m)
abbrev kLeg (X : Scope) (I : X.dom → Instance) :=
  Shape.ConstrainedForest.Leg X (fun i => (I i).Vertex) (kIdx X I)

abbrev instanceFields (X : Scope) (I : X.dom → Instance) :=
  let E := kFin X (fun i => (I i).m)
  let V := kIdx X I
  let endKind := E.arr V
  (kNat X).pair ((kNat X).pair (endKind.pair (endKind.pair
    ((E.arr (kRat X)).pair ((V.arr (kBool X)).arr (kBool X))))))

def fieldsOf (I : Instance) := (I.n,I.m,I.left,I.right,I.price,I.f)

def Shape.ConstrainedForest.Instance (X : Scope) : Kind X (fun _ => _root_.ConstrainedForest.Instance) where
  atMap {Y} _ I := Ok (instanceFields Y I) (fun i => fieldsOf (I i))
  pull {Y _Z} _ g I h := Ok.weaken (K:=instanceFields Y I) (a:=fun i => fieldsOf (I i)) h g
  vac {Y} _ I h := Ok.vac (instanceFields Y I) _ h
  glue {Y} _ I _ hb h := Ok.cases (K:=instanceFields Y I) (a:=fun i => fieldsOf (I i)) hb h

abbrev kInst := Shape.ConstrainedForest.Instance

variable {I : _root_.ConstrainedForest.Instance}
def actionCode : I.Action → Sum I.Row I.Plan
  | .separate r => .inl r
  | .merge p => .inr p
def pinCode : Pin I → Sum I.Vertex (Trail I × Leg I.Vertex × Rat × Rat)
  | .site a => .inl a
  | .mid p q t u => .inr (p,q,t,u)
def linkCode : Link I → Sum (Trail I) (Sum (Leg I.Vertex) (Sum I.Vertex (I.Vertex × I.Vertex)))
  | .path p => .inl p
  | .table e => .inr (.inl e)
  | .access x => .inr (.inr (.inl x))
  | .reserve a b => .inr (.inr (.inr (a,b)))

def Shape.ConstrainedForest.Instance.Action (X : Scope) (I : X.dom → _root_.ConstrainedForest.Instance) :
    Kind X (fun i => (I i).Action) :=
  ((Shape.ConstrainedForest.Instance.Row X I).sum
    (Shape.ConstrainedForest.Instance.Plan X I)).field fun _ => actionCode

def Shape.ConstrainedForest.Instance.TrailSystem.Pin (X : Scope)
    (I : X.dom → _root_.ConstrainedForest.Instance) :
    Kind X (fun i => _root_.ConstrainedForest.Instance.TrailSystem.Pin (I i)) :=
  ((kIdx X I).sum ((kTrail X I).pair
    ((kLeg X I).pair ((kRat X).pair (kRat X))))).field fun _ => pinCode

def Shape.ConstrainedForest.Instance.TrailSystem.Link (X : Scope)
    (I : X.dom → _root_.ConstrainedForest.Instance) :
    Kind X (fun i => _root_.ConstrainedForest.Instance.TrailSystem.Link (I i)) :=
  ((kTrail X I).sum ((kLeg X I).sum ((kIdx X I).sum
    ((kIdx X I).pair (kIdx X I))))).field fun _ => linkCode
end

pt_record _root_.ConstrainedForest.Instance.TrailSystem.Engine
pt_record _root_.ConstrainedForest.Instance.TrailSystem.Fragment
pt_record _root_.ConstrainedForest.Instance.TrailSystem.Palette
pt_record _root_.ConstrainedForest.Instance.TrailSystem.Draw
end ConstrainedForest.PT

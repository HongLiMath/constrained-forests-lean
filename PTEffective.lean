import PTStrip
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The uniform running-time premises concern only the independently supplied algorithms. We use the same solver at every dimension, including in recursive calls. The higher-order LP premise allows a polynomial-time optimization oracle. -/
open Instance Instance.TrailSystem BSet Off
noncomputable section
abbrev kBatch := Shape.ConstrainedForest.Instance.Batch
abbrev kLP {X : Scope} {A B : X.dom → Type} (K : Kind X A) (L : Kind X B) :=
  let u := K.arr (kRat X)
  let v := L.arr (kRat X)
  K.seq.arr (L.seq.arr ((K.arr v).arr (u.arr (v.arr v))))
abbrev kPairLP (X : Scope) (n : X.dom → Nat) :=
  kLP (kMask X n) ((kFin X n).pair (kFin X n))
abbrev kRecovery {X : Scope} {A : X.dom → Type} (K : Kind X A) :=
  let v := K.arr (kRat X)
  K.seq.arr (v.arr ((v.arr K.seq).arr (kLaw K.seq)))
abbrev kCircuit (X : Scope) :=
  let v := (kBool X).seq
  v.seq.arr ((v.pair v).seq.arr (v.arr v.seq))

structure Effective (R : Subroutines) : Prop where
  trees : ∀ (X : Scope) (I : X.dom → Instance), Ok (kInst X) I →
    Ok ((kPoint X I).arr (kCut X I).seq) (fun i => R.trees (I i))
  cuts : ∀ (X : Scope) (I : X.dom → Instance), Ok (kInst X) I →
    Ok ((kPoint X I).arr (kPinCut X I)) (fun i => R.cuts (I i))
  split : ∀ (X : Scope) (n m : X.dom → Nat), WI X n → WI X m →
    Ok (kSplitAt X n m) (fun i => @R.split (n i) (m i))
  search : ∀ (X : Scope) (n : X.dom → Nat), WI X n →
    Ok (kSolver (kNode X n)) (fun i => R.search (n i))
  pinned : ∀ (X : Scope) (I : X.dom → Instance), Ok (kInst X) I →
    Ok (kSolver (kPin X I)) (fun i => R.pinned (I i))
  cover : ∀ (X : Scope) (n : X.dom → Nat), WI X n →
    Ok (kPairLP X n) (fun i => R.cover (n i))
  matchPairs : ∀ (X : Scope) (I : X.dom → Instance), Ok (kInst X) I →
    Ok (kMatcher (kLink X I) (kCut X I)) (fun i => R.matchPairs (I i))
  recover : ∀ (X : Scope) (I : X.dom → Instance), Ok (kInst X) I →
    Ok (kRecovery (kLink X I)) (fun i => R.recover (I i))
  circuit : ∀ X : Scope, Ok (kCircuit X) (fun _ => R.circuit)
end

set_option maxHeartbeats 0
def engineRoot {I : Instance} (w : I.Site) (v : I.Vertex) :=
  ((List.finRange I.n).find? (w.localTerm v)).getD v
pt_derive engineRoot

namespace Effective
variable {R : Subroutines} (h : Effective R) (hr : R.External)
    (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (w : ∀ i, (I i).Site) (hw : Ok (kSite X I) w)
    (v : ∀ i, (I i).Vertex) (hv : Ok (kIdx X I) v)
include h hi hw hv
theorem engine : Ok (kEngine X I) (fun i => R.engine (I i) (w i) (v i)) :=
  ⟨h.search X _ hi.1,⟨h.pinned X I hi,h.cover X _ hi.1⟩,
   Rules.ConstrainedForest.PT.engineRoot X I hi w hw v hv⟩

include hr
theorem makeBatch : Ok (kBatch X I) (fun i => R.strip (I i) (w i) (v i)) := by
  have hs : Ok (kSplit X) (fun _ => @R.split) :=
    ⟨fun _ => hr.splitOff,fun {_} _ n m => h.split _ n m⟩
  exact Rules.ConstrainedForest.Instance.Site.stripBatch X I hi w hw v hv
    _ (h.engine X I hi w hw v hv) _ (h.cuts X I hi (Map.ident X) (fun i => (w i).y) hw.1)
    _ hs _ (h.matchPairs X I hi) _ (h.recover X I hi) _ (h.circuit X)
end Effective
#print axioms Effective.makeBatch
end ConstrainedForest.PT

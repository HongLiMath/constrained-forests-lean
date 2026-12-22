import ClassicalCuts
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The external boundary after specialization to standard optimization problems. None of the seven solvers has a proper requirement function, a rounding rule or a forest subproblem as input. All type parameters below are just labels. The same solver is used with different label sets. -/
open Instance Instance.TrailSystem Off FG
namespace Library
set_option maxHeartbeats 1200000
structure Algorithms where
  tree : TreeRoutine
  cut : (α : Type) → CutSolver α
  split : SplitOne
  lp : (α β : Type) → CoverLP α β
  matching : (α β : Type) → Matcher α β
  recover : (α : Type) → Decomposer α
  tour : CircuitFinder

structure Correct (A : Algorithms) : Prop where
  gomoryHu : CutTreeTheorem A.tree
  maxFlow : ∀ α, MinSource (A.cut α)
  mader : Mader A.split
  duality : ∀ α β, StrongDuality (A.lp α β)
  edmonds : ∀ α β, Matching.Edmonds (A.matching α β)
  recovery : ∀ α, ConvexRecovery (A.recover α)
  hierholzer : Hierholzer A.tour

/-- Uniform versions of the external algorithmic theorems. A label admits
a lossless polynomial encoding. The LP and matching inputs are lists and
their matrix or incidence entries. Recovery uses a minimization oracle.
The closure conditions use the bounded program calculus compiled by
Read.compile. There is no unit-cost instruction for a solver. -/
structure Efficient (A : Algorithms) : Prop where
  tree : ∀ (X : Scope) (n : X.dom → Nat), WI X n →
    Ok ((kLegs (kFin X n)).arr (kMask X n).seq) (fun i => A.tree (n i))
  cut : ∀ (X : Scope) (B : X.dom → Type) (K : Kind X B), Codec K →
    Ok (kSolver K) (fun i => A.cut (B i))
  split : ∀ (X : Scope) (n m : X.dom → Nat), WI X n → WI X m →
    Ok (kSplitAt X n m) (fun i => @A.split (n i) (m i))
  lp : ∀ (X : Scope) (B C : X.dom → Type) (K : Kind X B) (L : Kind X C), Codec K → Codec L →
    Ok (kLP K L) (fun i => A.lp (B i) (C i))
  matching : ∀ (X : Scope) (B C : X.dom → Type) (K : Kind X B) (L : Kind X C), Codec K → Codec L →
    Ok (kMatcher K L) (fun i => A.matching (B i) (C i))
  recover : ∀ (X : Scope) (B : X.dom → Type) (K : Kind X B), Codec K →
    Ok (kRecovery K) (fun i => A.recover (B i))
  tour : ∀ X : Scope, Ok (kCircuit X) (fun _ => A.tour)

def Algorithms.specialize (A : Algorithms) : Subroutines where
  trees I := atTree I (A.tree I.n)
  cuts I := atCut I (A.cut I.Vertex)
  split := A.split
  search n := A.cut (Node n)
  pinned I := A.cut (Pin I)
  cover n := A.lp (Planar.Mask n) (Fin n × Fin n)
  matchPairs I := A.matching (Link I) I.Cut
  recover I := A.recover (Link I)
  circuit := A.tour

variable {A : Algorithms}

theorem Correct.specialize (h : Correct A) (bg : Near.BenczurGoemans)
    {π : Planar.Drawing} (arrange : Planar.Arrangement π) (glue : Planar.OneSum π)
    (kpr : Planar.KPR π) (color : Rect.Asinowski) :
    A.specialize.External :=
  ⟨pins h.maxFlow,rooted h.gomoryHu,h.mader,fun _ => h.maxFlow _,fun _ => h.maxFlow _,
    fun _ => h.duality _ _,fun _ => h.edmonds _ _,fun _ => h.recovery _,h.hierholzer,
    bg,⟨π,arrange,glue,kpr⟩,color⟩

theorem Efficient.specialize (h : Efficient A) : Effective A.specialize where
  trees X I hi := by
    intro Y f y hy
    have hj : Ok (kInst Y) (fun i => I (f i)) := hi.weaken f
    exact Rules.ConstrainedForest.PT.Library.atTree Y _ hj _ (h.tree Y _ hj.1) y hy
  cuts X I hi := by
    intro Y f y hy
    have hj : Ok (kInst Y) (fun i => I (f i)) := hi.weaken f
    have hc : Ok (kSolver (kIdx Y (fun i => I (f i))))
        (fun i => A.cut (I (f i)).Vertex) :=
      h.cut Y _ _ (Codec.fin Y (fun i => (I (f i)).n))
    intro Z g X hX
    exact Rules.ConstrainedForest.PT.Library.atCut Y _ hj (fun i => A.cut (I (f i)).Vertex)
      @hc y hy g X hX
  split := h.split
  search X n _ := h.cut X _ _ (Codec.fin X n).opt
  pinned X I hi := h.cut X _ _ (Storage.ConstrainedForest.Instance.TrailSystem.Pin X I hi)
  cover X n hn := h.lp X _ _ _ _ (cMask X n hn) ((Codec.fin X n).pair (Codec.fin X n))
  matchPairs X I hi := h.matching X _ _ _ _
    (Storage.ConstrainedForest.Instance.TrailSystem.Link X I hi)
    (cMask X _ hi.1)
  recover X I hi := h.recover X _ _ (Storage.ConstrainedForest.Instance.TrailSystem.Link X I hi)
  circuit := h.tour

#print axioms Correct.specialize
#print axioms Efficient.specialize
end Library
end ConstrainedForest.PT

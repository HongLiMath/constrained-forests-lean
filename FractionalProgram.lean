import ExternalLibrary
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The direct rounding guarantee for a supplied point in the manuscript's relaxation has the same oracle and bit complexity guarantee. The input contains the point but no certificate that the exponentially many rows hold. -/
open Instance
set_option maxHeartbeats 1200000

def pointData (I : Instance) (x : I.Point) : Word :=
  .node (binaryData I) (arr Word.frac (List.ofFn x))
structure FractionalInput where
  graph : Instance
  point : graph.Point
  valid : graph.Relaxation point
def fractionalScope : Scope :=
  ⟨FractionalInput,fun i => pointData i.graph i.point,fun i => requirement i.graph⟩

def roundPoint (I : Instance) (s : I.Forest) (A : I.Rounder) (x : I.Point) :=
  if (I.N:Rat)*(gain*gain)<1 then s else
    match A x with
    | .inl F => I.candidate s F
    | .inr _ => s
pt_derive roundPoint

theorem roundPoint_eq (R : Subroutines) {I : Instance} {x : I.Point} (h : I.Relaxation x) :
    roundPoint I (I.seed h.full) (R.round I) x = R.convert x h := by
  unfold roundPoint Subroutines.convert
  split
  · rfl
  cases R.round I x <;> rfl

def pointForest (I : Instance) (A : I.Rounder) (x : I.Point) (h : I.feasible BSet.all) :=
  roundPoint I (I.seed h) A x

pt_derive pointForest

theorem writeForest {X : Scope} (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (F : ∀ i, (I i).Forest) (hf : Ok (kForest X I) F) :
    Read X (fun i => answer (I i) (some (F i))) := by
  let c := Storage.ConstrainedForest.Instance.Forest X I hi
  exact c.opt.put (x:=fun i => some (F i)) (Ok.some (K:=kForest X I) @hf)

theorem encodePoint {X : Scope} (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (A : ∀ i, (I i).Rounder) (ha : Ok (kRound X I) A)
    (x : ∀ i, (I i).Point) (hp : Ok (kPoint X I) x)
    (hall : ∀ i, (I i).feasible BSet.all) :
    Read X (fun i => answer (I i) (some (pointForest (I i) (A i) (x i) (hall i)))) :=
  writeForest (X:=X) I hi (fun i => pointForest (I i) (A i) (x i) (hall i))
    (Rules.ConstrainedForest.PT.pointForest X I hi A @ha x @hp hall)

theorem fractionalData : Ok (kInst fractionalScope) FractionalInput.graph ∧
    Ok (kPoint fractionalScope FractionalInput.graph) FractionalInput.point := by
  let I := FractionalInput.graph
  have hx : Read fractionalScope (fun i : FractionalInput =>
      Word.node (binaryData i.graph) (arr Word.frac (List.ofFn i.point))) := .input _
  let f : fractionalScope ⟶ₚ binaryProblems := ⟨I,fun _ => rfl,hx.left⟩
  let g : binaryProblems ⟶ₚ problems := ⟨id,fun _ => rfl,decode⟩
  have hi : Ok (kInst fractionalScope) I := data.weaken (g ∘ₚ f)
  have hp : Ok (kPoint fractionalScope I) FractionalInput.point :=
    ((Codec.rat fractionalScope).fn hi.2.1).unpack (x:=FractionalInput.point) hx.right
  exact ⟨hi,@hp⟩

theorem Effective.convert {R : Subroutines} (h : Effective R) (hr : R.External) :
    Read fractionalScope (fun i : FractionalInput =>
      answer i.graph (some (pointForest i.graph (R.round i.graph) i.point i.valid.full))) :=
  encodePoint (X:=fractionalScope) FractionalInput.graph fractionalData.1
    (fun i => R.round i.graph) (h.round hr _ _ fractionalData.1)
    FractionalInput.point fractionalData.2 (fun i => i.valid.full)

theorem fractional_program {R : Subroutines} (hr : R.External) (h : Effective R) :
    ∃ p : Program, PolynomialTime p ∧ ∀ (I : Instance) (x : I.Point), I.Relaxation x →
      ∃ F : I.Forest, (∀ d, (p.run d (requirement I) (pointData I x)).out = answer I (some F)) ∧
        I.feasible F.edges ∧ I.acyclic F.edges ∧
          I.cost F.edges ≤ (2-halfPow (10^39))*I.weight x := by
  obtain ⟨p,hp⟩ := (h.convert hr).compile
  refine ⟨p,p.time,?_⟩
  intro I x hx
  refine ⟨R.convert x hx,?_,hr.fractional x hx⟩
  intro d
  exact (hp d ⟨I,x,hx⟩).trans (congrArg (fun F => answer I (some F)) (roundPoint_eq R hx))
#print axioms fractional_program
end ConstrainedForest.PT

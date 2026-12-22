import PTExactRows
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Input and output of the rounding-or-separation procedure. The word
is a pair of tagged fields with exactly one occupied. The first stores
edge bits and the second stores the row coefficients and its right-hand
side. There is no validity proof or hidden witness in either field. -/
open Instance
set_option maxHeartbeats 1500000

structure PointInput where
  graph : Instance
  point : graph.Point

def pointScope : Scope :=
  ⟨PointInput,fun i => pointData i.graph i.point,fun i => requirement i.graph⟩

def certificate (I : Instance) (u : Sum I.Edges I.Row) : Word :=
  .node (packOpt (fun F : I.Edges => arr .flag (List.ofFn F)) (inLeft u))
    (packOpt (fun r : I.Row => .node (arr .count (List.ofFn r.coeff)) (.count r.rhs)) (inRight u))

theorem pointInputData : Ok (kInst pointScope) PointInput.graph ∧
    Ok (kPoint pointScope PointInput.graph) PointInput.point := by
  let I := PointInput.graph
  have hx : Read pointScope (fun i : PointInput =>
      Word.node (binaryData i.graph) (arr Word.frac (List.ofFn i.point))) := .input _
  let f : pointScope ⟶ₚ binaryProblems := ⟨I,fun _ => rfl,hx.left⟩
  let g : binaryProblems ⟶ₚ problems := ⟨id,fun _ => rfl,decode⟩
  have hi : Ok (kInst pointScope) I := data.weaken (g ∘ₚ f)
  have hp : Ok (kPoint pointScope I) PointInput.point :=
    ((Codec.rat pointScope).fn hi.2.1).unpack (x:=PointInput.point) hx.right
  exact ⟨hi,@hp⟩

theorem encodeResult {X : Scope} (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (u : ∀ i, Sum (I i).Edges (I i).Row) (hu : Ok (kResult X I) u) :
    Read X (fun i => certificate (I i) (u i)) :=
  let c := (cMask X _ hi.2.1).sum (Storage.ConstrainedForest.Instance.Row X I hi)
  c.put (x:=u) hu

theorem writeCertificate {X : Scope} (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (K : ∀ i, (I i).Point → List (I i).Cut)
    (hk : Ok ((kPoint X I).arr (kCut X I).seq) K)
    (A : ∀ i, (I i).Rounder) (ha : Ok (kRound X I) A)
    (x : ∀ i, (I i).Point) (hp : Ok (kPoint X I) x) :
    Read X (fun i => certificate (I i) ((I i).separatePoint (K i) (A i) (x i))) :=
  encodeResult I hi (fun i => (I i).separatePoint (K i) (A i) (x i))
    (Rules.ConstrainedForest.Instance.separatePoint X I hi K @hk A @ha x @hp)

theorem Effective.separate {R : Subroutines} (h : Effective R) (hr : R.External) :
    Read pointScope (fun i : PointInput => certificate i.graph
      (i.graph.separatePoint (R.trees i.graph) (R.round i.graph) i.point)) :=
  writeCertificate (X:=pointScope) PointInput.graph pointInputData.1
    (fun i => R.trees i.graph) (h.trees _ _ pointInputData.1)
    (fun i => R.round i.graph) (h.round hr _ _ pointInputData.1)
    PointInput.point pointInputData.2

theorem separation_program {R : Subroutines} (hr : R.External) (h : Effective R) :
    ∃ p : Program, PolynomialTime p ∧ ∀ (I : Instance) (x : I.Point),
      I.inBox x → 1 ≤ (I.N:Rat)*(gain*gain) →
      ∃ u : Sum I.Edges I.Row,
        (∀ d, (p.run d (requirement I) (pointData I x)).out = certificate I u) ∧
        I.Meets x u := by
  obtain ⟨p,hp⟩ := (h.separate hr).compile
  refine ⟨p,p.time,?_⟩
  intro I x hx gate
  exact ⟨I.separatePoint (R.trees I) (R.round I) x,fun d => hp d ⟨I,x⟩,
    hr.separates I hx gate⟩
#print axioms separation_program
end ConstrainedForest.PT

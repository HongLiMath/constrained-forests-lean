import PTInput
import MachineSimulation
import MachineTime
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The graph is explicit. There is one unit record per vertex (including isolated vertices), followed by two binary endpoint arrays and one array of reduced binary rationals. Array lengths determine n and m. The requirement function is provided only by the value oracle. -/
set_option maxHeartbeats 1200000
def endpointArray {n m : Nat} (v : Fin m → Fin n) :=
  arr .frac (List.ofFn (fun j => ((v j).val : Rat)))
def binaryData (I : Instance) : Word :=
  .node (pack (List.replicate I.n .nil)) (.node (endpointArray I.left)
    (.node (endpointArray I.right) (arr .frac (List.ofFn I.price))))
def binaryProblems : Scope := ⟨Instance,binaryData,requirement⟩

theorem endpointRead {X : Scope} {n m : X.dom → Nat} (hn : WI X n) (hm : WI X m)
    (v : ∀ i, Fin (m i) → Fin (n i)) (h : Read X (fun i => endpointArray (v i))) :
    Read X (fun i => arr (fun x => .count x.val) (List.ofFn (v i))) := by
  let t := fun i j => ((v i j).val:Rat)
  have ht : Ok ((kFin X m).arr (kRat X)) t := ((Codec.rat X).fn hm).unpack (x:=t) h
  apply ((Codec.fin X n).fn hm).put (x:=v)
  intro Y f j hj
  have he := Read.two (a:=fun i => t (f i) (j i)) (b:=fun i => n (f i))
    Two.bounded (ht f j hj) (hn.pull f)
  apply he.change
  intro i
  dsimp only [t]
  rw [← Rat.intCast_natCast,Rat.floor_intCast,Int.toNat_natCast,
    Nat.min_eq_left (Nat.le_of_lt (v (f i) (j i)).isLt)]

theorem decode : Read binaryProblems graphData := by
  have h : Read binaryProblems (fun I : Instance =>
      Word.node (pack (List.replicate I.n .nil)) (.node (endpointArray I.left)
        (.node (endpointArray I.right) (arr .frac (List.ofFn I.price))))) := .input _
  have hn : WI binaryProblems (fun I : Instance => I.n) :=
    (Read.one (a:=fun I : Instance => List.replicate I.n .nil) One.len h.left).change
      (fun _ => by rw [List.length_replicate])
  have hm : WI binaryProblems (fun I : Instance => I.m) :=
    (Read.one (a:=fun I : Instance => (List.ofFn I.price).map Word.frac)
      One.len h.right.right.right).change (fun _ => by rw [List.length_map,List.length_ofFn])
  exact .pair hn (.pair hm (.pair
    (endpointRead hn hm (fun I => I.left) h.right.left)
    (.pair (endpointRead hn hm (fun I => I.right) h.right.right.left) h.right.right.right)))

theorem Effective.binary {R : Instance.Subroutines} (h : Effective R) (hr : R.External) :
    Read binaryProblems (fun I => answer I (R.run I)) :=
  Read.sub (X:=problems) (Y:=binaryProblems) (z:=fun I => answer I (R.run I)) id
    (fun _ => rfl) decode (h.oracleProgram hr)

theorem Effective.program {R : Instance.Subroutines} (h : Effective R) (hr : R.External) :
    ∃ p : Program, PolynomialTime p ∧
      ∀ d I, (p.run d (requirement I) (binaryData I)).out = answer I (R.run I) := by
  obtain ⟨p,he⟩ := (h.binary hr).compile
  exact ⟨p,p.time,he⟩
#print axioms Effective.program
end ConstrainedForest.PT

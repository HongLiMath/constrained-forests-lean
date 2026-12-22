import PTUnwind
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Uniform polynomial time of the full recursion. The arbitrary stopping index is encoded in unary. For the main algorithm this index is one plus the terminal count. -/
open Instance BSet
set_option maxHeartbeats 1700000
noncomputable abbrev kRow := Shape.ConstrainedForest.Instance.Row
noncomputable abbrev kResult (X : Scope) (I : X.dom → Instance) :=
  (kEdges X I).sum (kRow X I)
namespace Contraction
noncomputable abbrev kFrame := Shape.ConstrainedForest.PT.Contraction.Frame
noncomputable abbrev kToken (X : Scope) (I : X.dom → Instance) :=
  (kRow X I).sum ((kEdges X I).arr (kEdges X I))
def bits (I : Instance) := (arr Word.frac (List.ofFn I.price)).size

theorem price (I : Instance) : PricesAt I (bits I) := by
  obtain ⟨d,hd,h⟩ := GridFor.arr (List.ofFn I.price)
  exact ⟨d,hd,fun e => h _ (List.mem_ofFn.mpr ⟨e,rfl⟩)⟩

variable {X : Scope} {I : X.dom → Instance} {y : ∀ i, (I i).Point} {n : X.dom → Nat}
theorem memory (hi : Ok (kInst X) I) (hn : WI X n) :
    FitsOn (kFrame X I) (fun i q => PricesAt q.graph (bits (I i)+increment (I i)*n i)) := by
  have hb : Limited X (fun i => bits (I i)) :=
    Limited.size ((Codec.rat X).fn hi.2.1) (a:=fun i => (I i).price) hi.2.2.2.2.1
  have hv := Rules.ConstrainedForest.PT.Contraction.increment X I hi
  have hl := hb.add ((Limited.of_read hv).mul (.of_read hn))
  have hs := ((Fits.fin hi.1).on.fn hi.1).pair ((FitsOn.grid hl).fn hi.2.1)
  apply (hs.field (B:=fun i => Frame (I i)) (fun _ q => (q.vertex,q.cost))
    (by intro i a b e; cases a; cases b; simp_all)).weaken
  rintro i q ⟨d,hd,h⟩
  exact ⟨fun _ => trivial,fun e => ⟨d,hd,h e⟩⟩

theorem step {r : Rule} (hr : RuleCost r) (hi : Ok (kInst X) I) (hy : Ok (kPoint X I) y)
    {q : ∀ i, Frame (I i)} (hq : Ok (kFrame X I) q) :
    Ok ((kFrame X I).pair (kToken X I).seq)
      (fun i => dispatch (q i) (r (q i).graph (y i))) := by
  have hj := Rules.ConstrainedForest.PT.Contraction.Frame.graph X I hi q hq
  exact Rules.ConstrainedForest.PT.Contraction.dispatch X I hi q hq _
    (hr X _ hj (Map.ident X) y hy)

theorem cost (R : Subroutines) (hr : RuleCost (decision R)) (hi : Ok (kInst X) I)
    (hy : Ok (kPoint X I) y) (hn : WI X n) :
    Ok (kResult X I) (fun i => recurse (decision R) (n i) (I i) (y i)) := by
  let r := decision R
  have hx : Ok ((kFrame X I).arr (kFrame X I)) (fun i => next r (y i)) := by
    intro Y f q hq
    exact (step (I:=fun i => I (f i)) (y:=fun i => y (f i)) hr (hi.weaken f)
      (hy.weaken f) (q:=q) hq).1
  have ho : Ok ((kFrame X I).arr (kToken X I).seq) (fun i => emit r (y i)) := by
    intro Y f q hq
    exact (step (I:=fun i => I (f i)) (y:=fun i => y (f i)) hr (hi.weaken f)
      (hy.weaken f) (q:=q) hq).2
  have hz := Rules.ConstrainedForest.PT.Contraction.start X I hi
  have ht := Trace.cost (next:=fun i => next r (y i)) (send:=fun i => emit r (y i))
    (memory hi hn) hz hn @hx @ho (by
      intro i j hj
      obtain ⟨d,hd,hp⟩ := sizes (y i) (start (I i)) R (price (I i)) j
      have le := Nat.add_le_add_left (Nat.mul_le_mul_left (increment (I i)) hj) (bits (I i))
      exact ⟨d,hd.mono le,fun e => (hp e).mono le⟩)
  apply Ok.congr _ (fun i => same r (y i) (n i))
  exact Rules.ConstrainedForest.PT.Contraction.finish X I hi _ ht.1

def fuel (I : Instance) := I.terminals+1
pt_derive fuel
end Contraction

theorem Effective.round {R : Subroutines} (h : Effective R) (hr : R.External)
    (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I) :
    Ok ((kPoint X I).arr (kResult X I)) (fun i => R.round (I i)) := by
  intro Y f x hx
  have hj : Ok (kInst Y) (fun i => I (f i)) := hi.weaken f
  have hy : Ok (kPoint Y (fun i => I (f i))) (fun i => (I (f i)).gridPoint (x i)) :=
    Rules.ConstrainedForest.Instance.gridPoint Y _ hj x hx
  have hn := Rules.ConstrainedForest.PT.Contraction.fuel Y _ hj
  exact Contraction.cost R (h.step hr) hj @hy hn
#print axioms Effective.round
end ConstrainedForest.PT

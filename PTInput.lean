import PTAttempt
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Input to the oracle program consists of counts, endpoint arrays and reduced rational prices. Requirement queries are bit vectors. The result consists of a feasibility flag and, on success, the incidence vector of a forest. No proof object is part of the input. -/
open Instance
set_option maxHeartbeats 900000
def graphData (I : Instance) : Word :=
  .node (.count I.n) (.node (.count I.m)
    (.node (arr (fun v => .count v.val) (List.ofFn I.left))
      (.node (arr (fun v => .count v.val) (List.ofFn I.right))
        (arr .frac (List.ofFn I.price)))))

def requirement (I : Instance) (s : List Bool) : Bool :=
  I.f (fun v => s[v.val]?.getD false)

def problems : Scope := ⟨Instance,graphData,requirement⟩
def answer (I : Instance) (o : Option I.Forest) :=
  packOpt (fun F : I.Forest => arr .flag (List.ofFn F.edges)) o

theorem ask (I : Instance) (S : I.Cut) : requirement I (List.ofFn S)=I.f S := by
  unfold requirement
  apply congrArg I.f
  funext v
  simp

theorem data : Ok (kInst problems) (fun I => I) := by
  have h : Read problems (fun I : Instance =>
      Word.node (.count I.n) (.node (.count I.m)
        (.node (arr (fun v => .count v.val) (List.ofFn I.left))
          (.node (arr (fun v => .count v.val) (List.ofFn I.right))
            (arr .frac (List.ofFn I.price)))))) := .input _
  have hn : WI problems (fun I : Instance => I.n) := h.left
  have hm : WI problems (fun I : Instance => I.m) := h.right.left
  let c := (Codec.fin problems (fun I : Instance => I.n)).fn hm
  refine ⟨hn,hm,c.unpack (x:=fun I : Instance => I.left) h.right.right.left,
    c.unpack (x:=fun I : Instance => I.right) h.right.right.right.left,
    ((Codec.rat problems).fn hm).unpack (x:=fun I : Instance => I.price)
      h.right.right.right.right,?_⟩
  intro Y f S hs
  have hv := ((Codec.bool Y).fn (hn.pull f)).put (x:=S) hs
  apply (Read.query (s:=fun i => List.ofFn (S i)) hv).change
  intro i
  rw [← f.same i]
  exact congrArg Word.flag (ask (f i) (S i))

def OracleProgram (solve : (I : Instance) → Option I.Forest) :=
  Read problems (fun I => answer I (solve I))

theorem Effective.oracleProgram {R : Subroutines} (h : Effective R) (hr : R.External) :
    OracleProgram R.run := by
  have hi := h.run hr problems (fun I => I) data
  let c := Storage.ConstrainedForest.Instance.Forest problems (fun I => I) data
  exact c.opt.put (x:=fun I => R.run I) hi

#print axioms Effective.oracleProgram
end ConstrainedForest.PT

import PTBranch
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
open Instance.TrailSystem
variable {X : Scope} {I : X.dom → Instance} {D : X.dom → Type} {U : Kind X D}

theorem Ok.pinCase {s : ∀ i, Pin (I i)} {a : ∀ i, (I i).Vertex → D i}
    {b : ∀ i, Trail (I i) → Leg (I i).Vertex → Rat → Rat → D i}
    (h : Ok (kPin X I) s) (ha : Ok ((kIdx X I).arr U) a)
    (hb : Ok ((kTrail X I).arr ((kLeg X I).arr ((kRat X).arr ((kRat X).arr U)))) b) :
    Ok U (fun i => Pin.casesOn (motive:=fun _ => D i) (s i) (a i) (b i)) := by
  let K := (kTrail X I).pair ((kLeg X I).pair ((kRat X).pair (kRat X)))
  let c := fun i (q : Trail (I i) × Leg (I i).Vertex × Rat × Rat) =>
    b i q.1 q.2.1 q.2.2.1 q.2.2.2
  have hc : Ok (K.arr U) c := by
    intro Y f q hq
    exact hb f _ hq.1 (Map.ident _) _ hq.2.1 (Map.ident _) _ hq.2.2.1 (Map.ident _) _ hq.2.2.2
  apply (Ok.sumCase (s:=fun i => pinCode (s i)) (K:=kIdx X I) (L:=K)
    (a:=a) (b:=c) h @ha @hc).congr
  intro i
  cases s i <;> rfl

theorem Ok.actionCase {s : ∀ i, (I i).Action} {a : ∀ i, (I i).Row → D i}
    {b : ∀ i, (I i).Plan → D i}
    (h : Ok (kAction X I) s) (ha : Ok ((Shape.ConstrainedForest.Instance.Row X I).arr U) a)
    (hb : Ok ((Shape.ConstrainedForest.Instance.Plan X I).arr U) b) :
    Ok U (fun i => Instance.Action.casesOn (motive:=fun _ => D i) (s i) (a i) (b i)) := by
  apply (Ok.sumCase (s:=fun i => actionCode (s i)) (a:=a) (b:=b) h @ha @hb).congr
  intro i
  cases s i <;> rfl

theorem Ok.linkCase {s : ∀ i, Link (I i)} {a : ∀ i, Trail (I i) → D i}
    {b : ∀ i, Leg (I i).Vertex → D i} {c : ∀ i, (I i).Vertex → D i}
    {d : ∀ i, (I i).Vertex → (I i).Vertex → D i}
    (h : Ok (kLink X I) s) (ha : Ok ((kTrail X I).arr U) a)
    (hb : Ok ((kLeg X I).arr U) b) (hc : Ok ((kIdx X I).arr U) c)
    (hd : Ok ((kIdx X I).arr ((kIdx X I).arr U)) d) :
    Ok U (fun i => Link.casesOn (motive:=fun _ => D i) (s i) (a i) (b i) (c i) (d i)) := by
  let V := kIdx X I
  let e := fun i (p : (I i).Vertex × (I i).Vertex) => d i p.1 p.2
  have he : Ok ((V.pair V).arr U) e := by
    intro Y f q hq
    exact hd f _ hq.1 (Map.ident _) _ hq.2
  let R := fun i => Sum (I i).Vertex ((I i).Vertex × (I i).Vertex)
  let M := V.sum (V.pair V)
  let g := fun i (p : R i) => Sum.casesOn (motive:=fun _ => D i) p (c i) (e i)
  have hg : Ok (M.arr U) g := by
    apply Ok.lam
    intro Y f q hq
    exact Ok.sumCase (K:=V.pre f) (L:=(V.pair V).pre f) (U:=U.pre f) (s:=q)
      (a:=fun i => c (f i)) (b:=fun i => e (f i)) hq (hc.weaken f) (he.weaken f)
  let r := fun i (p : Sum (Leg (I i).Vertex) (R i)) =>
    Sum.casesOn (motive:=fun _ => D i) p (b i) (g i)
  have hr : Ok (((kLeg X I).sum M).arr U) r := by
    apply Ok.lam
    intro Y f q hq
    exact Ok.sumCase (K:=(kLeg X I).pre f) (L:=M.pre f) (U:=U.pre f) (s:=q)
      (a:=fun i => b (f i)) (b:=fun i => g (f i)) hq (hb.weaken f) (hg.weaken f)
  apply (Ok.sumCase (s:=fun i => linkCode (s i)) (a:=a) (b:=r) h @ha @hr).congr
  intro i
  cases s i <;> rfl
end ConstrainedForest.PT

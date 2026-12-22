import PTGrowth
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Star purchases on a common grid. Both successive identifications and the running price use only additions and selections from the previous chart. -/
open Kruskal
noncomputable abbrev kSpace := Shape.ConstrainedForest.Instance.Space
noncomputable abbrev kShop := Shape.ConstrainedForest.Instance.Shopping
noncomputable abbrev kChart := Shape.ConstrainedForest.Instance.Chart
namespace Shop
variable {I : Instance} (S : I.Space)
def contents (q : I.Shopping) :=
  q.pre :: (List.finRange I.n).flatMap fun a => List.ofFn (q.C.d a)
def advance (q : I.Shopping) := (S.pickStar q.C).elim q (fun t => t.buy q)
def emit (q : I.Shopping) := (S.pickStar q.C).elim [] (fun _ => [S.offer q])
pt_derive contents
pt_derive advance
pt_derive emit

def logData (k : Nat) (q : I.Shopping) :=
  (Trace.output (advance S) (emit S) q k, Trace.state (advance S) q k)

theorem trace (k : Nat) (q : I.Shopping) :
    (let t := logData S k q; (t.2,t.1 ++ [S.offer t.2])) = S.shop k q := by
  unfold logData
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Instance.Space.shop]
    cases h : S.pickStar q.C with
    | none =>
      have he := Trace.stop (next:=advance S) (send:=emit S) (s:=q)
        (by simp [advance,h]) (by simp [emit,h]) (k+1)
      simp only [he.1,he.2,List.nil_append]
    | some t =>
      have hn : advance S q=t.buy q := by simp [advance,h]
      have ho : emit S q=[S.offer q] := by simp [emit,h]
      rw [Trace.succ,Trace.tail,hn,ho]
      dsimp only
      rw [← ih]
      rfl

theorem identify {d r : Nat} (C : I.Chart) (h : ∀ a b, OnGrid d r (C.d a b)) (x y a b : I.Vertex) :
    OnGrid d (r+1) ((C.identify x y).d a b) := by
  rw [Instance.Chart.identify_d]
  unfold collapsed least
  split
  · exact (h a b).mono (Nat.le_succ _)
  exact (h a _).add (h b _)

theorem buy {d r : Nat} (q : I.Shopping) (h : ∀ a b, OnGrid d r (q.C.d a b))
    (hp : OnGrid d r q.pre) (t : I.Star) :
    (∀ a b, OnGrid d (r+3) ((t.buy q).C.d a b)) ∧ OnGrid d (r+3) (t.buy q).pre := by
  constructor
  · intro a b
    exact (identify _ (identify q.C h t.a t.b) t.a t.c a b).mono (Nat.le_succ _)
  exact (hp.mono (by omega : r ≤ r+2)).add (((h t.x t.a).add (h t.x t.b)).add
    ((h t.x t.c).mono (Nat.le_succ _)))

def base (q : I.Shopping) := (arr Word.frac (contents q)).size

theorem size (q : I.Shopping) (k : Nat) :
    let u := Trace.state (advance S) q k
    let b := base q + 3*k
    ∃ d, Scale d b ∧ (∀ a c, OnGrid d b (u.C.d a c)) ∧ OnGrid d b u.pre := by
  induction k with
  | zero =>
    obtain ⟨d,hd,h⟩ := GridFor.arr (contents q)
    refine ⟨d,hd,?_,h q.pre (by simp [contents])⟩
    intro a c
    exact h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,mem_all a,
      List.mem_ofFn.mpr ⟨c,rfl⟩⟩))
  | succ k ih =>
    obtain ⟨d,hd,h,hp⟩ := ih
    let u := Trace.state (advance S) q k
    simp only [Trace.state,Nat.mul_succ,← Nat.add_assoc]
    refine ⟨d,hd.mono (by omega),?_⟩
    change (∀ a b, OnGrid d (base q + 3*k+3) ((advance S u).C.d a b)) ∧
      OnGrid d (base q+3*k+3) (advance S u).pre
    rw [advance]
    cases he : S.pickStar u.C with
    | none =>
      exact ⟨fun a b => (h a b).mono (Nat.le_add_right _ 3),hp.mono (Nat.le_add_right _ 3)⟩
    | some t => exact buy u h hp t
end Shop

theorem fitsChart {X : Scope} (I : X.dom → Instance) (hi : Ok (kInst X) I)
    {b : X.dom → Nat} (hb : Limited X b) :
    FitsOn (kChart X I) (fun i C => ∀ a c, rsize (C.d a c) ≤ b i) := by
  have hn : WI X (fun i => (I i).n) := hi.1
  have hm : WI X (fun i => (I i).m) := hi.2.1
  have hr := ((Fits.mask hm).fn hn).fn hn
  have hd := ((FitsOn.rat hb).fn hn).fn hn
  have hf := (hd.pair hr.on).field (B:=fun i => (I i).Chart) (fun _ t => (t.d,t.road))
    (by intro i a c h; cases a; cases c; simp_all)
  exact hf.weaken (fun _ _ h => ⟨h,trivial⟩)

open Shop
theorem shopCost (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (S : ∀ i, (I i).Space) (hu : Ok (kSpace X I) S) (k : X.dom → Nat) (hk : WI X k)
    (q : ∀ i, (I i).Shopping) (hq : Ok (kShop X I) q) :
    Ok ((kEdges X I).seq.pair (kShop X I)) (fun i => logData (S i) (k i) (q i)) := by
  let r := fun i => base (q i)+3*k i
  have hl : Limited X r :=
    (Limited.size (Codec.rat X).seq (Rules.ConstrainedForest.PT.Shop.contents X I hi q hq)).add
      ((Limited.const X 3).mul (.of_read hk))
  let b := fun i => r i + r i + 4
  have hb : Limited X b := (hl.add hl).add (.const X 4)
  have hf := (Fits.mask (n:=fun i => (I i).m) hi.2.1).on
  have hc := ((fitsChart I hi hb).pair (hf.pair (FitsOn.rat hb))).field
    (B:=fun i => (I i).Shopping) (fun _ t => (t.C,t.F,t.pre))
    (by intro i a c h; cases a; cases c; simp_all)
  have ht : Ok ((kShop X I).arr (kShop X I)) (fun i => advance (S i)) := by
    intro Y f a ha
    exact Rules.ConstrainedForest.PT.Shop.advance Y _ (hi.weaken f) _ (hu.weaken f) a ha
  have ho : Ok ((kShop X I).arr (kEdges X I).seq) (fun i => emit (S i)) := by
    intro Y f a ha
    exact Rules.ConstrainedForest.PT.Shop.emit Y _ (hi.weaken f) _ (hu.weaken f) a ha
  refine Trace.cost (next:=fun i => advance (S i)) (send:=fun i => emit (S i))
    hc hq hk @ht @ho ?_
  intro i j hj
  obtain ⟨d,hd,h,hp⟩ := Shop.size (S i) (q i) j
  have he : base (q i)+3*j ≤ r i := by unfold r; omega
  exact ⟨fun a c => ((h a c).mono he).bits (hd.mono he),trivial,(hp.mono he).bits (hd.mono he)⟩

abbrev Rules.ConstrainedForest.PT.Shop.logData := shopCost
pt_via Instance.Space.shop using Shop.trace
#print axioms Rules.ConstrainedForest.Instance.Space.shop
end ConstrainedForest.PT

import PTRepresentatives
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Recomputing an entry of an output trace needs only the working partition, independently of the output alphabet. -/
namespace Form
variable {S E : Type}
def advance (p : S → Option E) (v : S → E → S) (s : S) :=
  (p s).elim s (v s)

def emit (p : S → Option E) (v : S → E → S) (k : Nat) (s : S) :=
  (List.range k).filterMap fun j =>
    p ((List.replicate j true).foldl (fun a _ => advance p v a) s)

theorem emit_succ (p : S → Option E) (v : S → E → S) (k : Nat) (s : S) :
    emit p v (k+1) s = (p s).toList ++ emit p v k (advance p v s) := by
  unfold emit
  rw [List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
  simp only [Function.comp_def,List.replicate_succ,List.foldl_cons,List.replicate_zero,List.foldl_nil]
  cases p s <;> rfl

theorem emit_none {p : S → Option E} {s : S} (v : S → E → S) (k : Nat) (h : p s=none) :
    emit p v k s=[] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [emit_succ,advance,h]
    exact ih
end Form

open Kruskal
variable {n : Nat}

def chosenEdge (P : BSet (Fin n)) (d : Table n) (B : Group n) : Option (Merge n) :=
  (choose P d B).map (fun z => ⟨B,z.1,z.2,d z.1 z.2⟩)

pt_derive chosenEdge

theorem loopEmit (P : BSet (Fin n)) (d : Table n) (k : Nat) (B : Group n) :
    Form.emit (chosenEdge P d) (fun _ q => q.next.cache) k B = Kruskal.loop P d k B := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    rw [Kruskal.loop]
    cases e : choose P d B with
    | none =>
      exact Form.emit_none _ _ (by unfold chosenEdge; rw [e]; rfl)
    | some z =>
      obtain ⟨a,b⟩ := z
      rw [Form.emit_succ,Form.advance,ih]
      unfold chosenEdge
      rw [e]
      rfl

theorem growEmit {α : Type} (E : Ends n α) (xs : List α) (w : α → Rat) (k : Nat) (B : Group n) :
    Form.emit (E.pick xs w) (fun C e => (E.merge C e).cache) k B = E.grow xs w k B := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    rw [Ends.grow]
    cases e : E.pick xs w B with
    | none => exact Form.emit_none _ _ e
    | some a =>
      rw [Form.emit_succ,Form.advance,ih,e]
      rfl

theorem firstTrace (a b : Fin n) (qs : Log n) :
    ((qs.find? fun q => q.B.cell a b || q.next.cell a b).map
      (fun q => if q.B.cell a b then 0 else q.p)).getD 0 = Kruskal.first a b qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.find?_cons,Kruskal.first]
    cases h : q.B.cell a b <;> cases g : q.next.cell a b <;> simp [h,ih]

theorem looseTrace {m : Nat} (P : BSet (Off.Node n)) (G : Off.Net n m) :
    (G.filterMap fun p => if p.src = p.dst then none else if P p.src = false then some p.src
      else if P p.dst = false then some p.dst else none).head? = Off.loose P G := by
  induction G with
  | nil => rfl
  | cons p G ih =>
    rw [List.filterMap_cons,Off.loose]
    by_cases h : p.src=p.dst <;> cases ha : P p.src <;> cases hb : P p.dst <;> simp [h,ih]

theorem rectTrace {α : Type} (t : Rect.Table α) (w : Rect.Window) :
    ((t.find? fun z => decide (w=z.1)).map Prod.snd).getD [] = Rect.pull t w := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨v,s⟩ := z
    rw [List.find?_cons,Rect.pull]
    by_cases h : w=v <;> simp [h,ih]

set_option maxHeartbeats 0
pt_via Kruskal.loop using loopEmit
pt_via Ends.grow using growEmit
pt_via Kruskal.first using firstTrace
pt_via Off.loose using looseTrace
pt_via Rect.pull using rectTrace
pt_derive Kruskal.run
pt_derive Kruskal.bott
pt_derive Ends.greedy
#print axioms Rules.ConstrainedForest.Kruskal.bott
end ConstrainedForest.PT

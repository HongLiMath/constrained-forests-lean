import PTMenus
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Worklist expansion with a strictly decreasing additive potential. The output is the concatenation of node labels in depth-first order. -/
namespace Stack
variable {α β : Type} (children : α → List α) (send : α → List β)

def next (q : List α) := q.head?.elim [] children ++ q.tail
def emit (q : List α) := q.head?.elim [] send
pt_derive next
pt_derive emit

variable (w : α → Nat)
def load (q : List α) := (q.map w).sum
def Decreases := ∀ x, load w (children x) < w x

variable {w children}
theorem add_load (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem step (h : Decreases children w) (x : α) (q : List α) :
    load w (next children (x::q)) < load w (x::q) := by
  change load w (children x ++ q) < _
  simp only [load,List.map_append,add_load,List.map_cons,List.sum_cons]
  exact Nat.add_lt_add_right (h x) _

theorem small (h : Decreases children w) (q : List α) (k : Nat) :
    load w (Trace.state (next children) q k) ≤ load w q := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Trace.state]
    apply Nat.le_trans _ ih
    cases Trace.state (next children) q k with
    | nil => exact Nat.le_refl _
    | cons x xs => exact Nat.le_of_lt (step h x xs)

theorem weight (h : Decreases children w) (q : List α) :
    q.length ≤ load w q ∧ ∀ x ∈ q, w x ≤ load w q := by
  induction q with
  | nil => simp [load]
  | cons x xs ih =>
    have := h x
    have he : load w (x::xs) = w x+load w xs := by simp [load]
    rw [he,List.length_cons]
    refine ⟨by omega,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Nat.le_add_right .. 
    exact Nat.le_trans (ih.2 y hy) (Nat.le_add_left ..)

theorem correct (h : Decreases children w) (answer : α → List β)
    (he : ∀ x, answer x=send x ++ (children x).flatMap answer)
    (q : List α) (k : Nat) (hk : load w q ≤ k) :
    Trace.output (next children) (emit send) q k = q.flatMap answer := by
  induction k generalizing q with
  | zero =>
    have hh := Nat.le_trans (weight h q).1 hk
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hh)]
    rfl
  | succ k ih =>
    cases q with
    | nil => exact (Trace.stop (next:=next children) (send:=emit send)
        (s:=[]) rfl rfl (k+1)).1
    | cons x xs =>
      rw [Trace.succ,ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (step h x xs) hk))]
      change send x ++ (children x ++ xs).flatMap answer = _
      rw [List.flatMap_append,List.flatMap_cons,he x,List.append_assoc]

theorem cost {X : Scope} {A B : X.dom → Type} {K : Kind X A} {L : Kind X B}
    {children : ∀ i, A i → List (A i)} {send : ∀ i, A i → List (B i)}
    {s : ∀ i, A i} {k : X.dom → Nat} (w : ∀ i, A i → Nat)
    (h : ∀ i, Decreases (children i) (w i)) (answer : ∀ i, A i → List (B i))
    (he : ∀ i x, answer i x=send i x ++ (children i x).flatMap (answer i))
    (hc : Ok (K.arr K.seq) children) (hv : Ok (K.arr L.seq) send)
    (hs : Ok K s) (hk : WI X k) (hi : ∀ i, w i (s i) ≤ k i)
    (hp : FitsOn K (fun i x => w i x ≤ k i)) :
    Ok L.seq (fun i => answer i (s i)) := by
  have hn : Ok (K.seq.arr K.seq) (fun i => next (children i)) := by
    intro Y f q hq
    exact Rules.ConstrainedForest.PT.Stack.next Y _ (K.pre f)
      (fun i => children (f i)) (hc.weaken f) q hq
  have ht : Ok (K.seq.arr L.seq) (fun i => emit (send i)) := by
    intro Y f q hq
    exact Rules.ConstrainedForest.PT.Stack.emit Y _ (K.pre f) _ (L.pre f)
      (fun i => send (f i)) (hv.weaken f) q hq
  have h0 : ∀ i, load (w i) [s i] ≤ k i := by simpa [load] using hi
  have hr := Trace.cost (next:=fun i => next (children i)) (send:=fun i => emit (send i))
    (hp.seq (.of_read hk)) (hs.cons (Ok.nil _)) hk @hn @ht (by
      intro i j _
      have hu := Nat.le_trans (small (h i) [s i] j) (h0 i)
      have ha := weight (h i) (Trace.state (next (children i)) [s i] j)
      exact ⟨Nat.le_trans ha.1 hu,fun x hx => Nat.le_trans (ha.2 x hx) hu⟩)
  exact hr.fst.congr fun i => by
    rw [correct (send i) (h i) (answer i) (he i) _ _ (h0 i)]
    simp
end Stack
end ConstrainedForest.PT

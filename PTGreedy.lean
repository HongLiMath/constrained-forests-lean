import PTMass
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Exact greedy packing. The state is a prefix of the output. Evaluating a remaining quota uses that prefix and the original weight function. -/
open GreedyPort
namespace Quotas
variable {α β : Type} [DecidableEq α] (F : β → List α) (w : α → Rat)

def add (s : Law β) (z : β) :=
  s ++ [Outcome.mk (offer F (fun x => w x - s.mean (uses F x)) z) z]
pt_derive add

theorem append (L : List β) (z : β) :
    add F w (issue F w L) z = issue F w (L++[z]) := by
  unfold add
  change issue F w L ++ [Outcome.mk (offer F (balance F w L) z) z] = _
  induction L generalizing w with
  | nil =>
    have he : balance F w [] = w := by funext x; simp [balance,issue,Law.mean,rs]; grind
    rw [he]
    rfl
  | cons a L ih =>
    have h : balance F w (a::L) = balance F (after F w a) L := funext fun x => balance_cons x
    rw [h,issue,List.cons_append,List.cons_append,issue,ih]

theorem loop (L : List β) : L.foldl (add F w) [] = issue F w L := by
  have he : ∀ s t : List β, t.foldl (add F w) (issue F w s) = issue F w (s++t) := by
    intro s t
    induction t generalizing s with
    | nil => simp
    | cons a t ih => rw [List.foldl_cons,append,ih]; simp
  exact he [] L

omit [DecidableEq α] in
theorem amount {d k : Nat} (z : β) (h : ∀ x ∈ F z, OnGrid d k (w x)) :
    OnGrid d k (offer F w z) := by
  unfold offer
  cases e : argmin w (F z) with
  | none => exact .zero _ _
  | some x => exact h _ (argmin_spec e).1

theorem mass {d k : Nat} (L : List β) (h : ∀ z ∈ L, ∀ x ∈ F z, OnGrid d k (w x)) :
    (issue F w L).length = L.length ∧ ∀ e ∈ issue F w L, e.val ∈ L ∧ OnGrid d (k+L.length) e.prob := by
  induction L generalizing w k with
  | nil => simp [issue]
  | cons z L ih =>
    have hu := amount F w z (h z (by simp))
    have ht : ∀ a ∈ L, ∀ x ∈ F a, OnGrid d (k+1) (after F w z x) := by
      intro a ha x hx
      apply (h a (List.mem_cons_of_mem _ ha) x hx).sub
      unfold uses ind
      split
      · rw [Rat.mul_one]; exact hu
      rw [Rat.mul_zero]; exact .zero _ _
    obtain ⟨hl,hv⟩ := ih _ ht
    rw [issue,List.length_cons,List.length_cons,hl]
    refine ⟨rfl,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨List.mem_cons_self,hu.mono (Nat.le_add_right ..)⟩
    exact ⟨List.mem_cons_of_mem _ (hv e he).1, (hv e he).2.mono (by omega)⟩
end Quotas

theorem issueCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (B : X.dom → Type) (L : Kind X B) (b : Codec L)
    (d : ∀ i, DecidableEq (A i)) (F : ∀ i, B i → List (A i)) (hf : Ok (L.arr K.seq) F)
    (w : ∀ i, A i → Rat) (hw : Ok (K.arr (kRat X)) w)
    (s : ∀ i, List (B i)) (hs : Ok L.seq s) :
    Ok (kLaw L) (fun i => @issue (A i) (B i) (d i) (F i) (w i) (s i)) := by
  let T := fun i => ((s i).flatMap (F i)).map (w i)
  let t := fun i => (arr Word.frac (T i)).size
  have hl : Limited X t := Limited.size (Codec.rat X).seq
    (Ok.map (p:=w) (Ok.flatMap (p:=F) hs @hf) @hw)
  have hn := Limited.of_read hs.length
  have hc := ((FitsOn.grid (hl.add hn)).pair (FitsOn.mem b hs)).field
    (B:=fun i => Outcome (B i)) (fun _ e => (e.prob,e.val))
    (by intro i x y h; cases x; cases y; simp_all)
  let f := fun i => @Quotas.add (A i) (B i) (d i) (F i) (w i)
  have ht : Ok ((kLaw L).arr (L.arr (kLaw L))) f := by
    apply Ok.lam2
    intro Y g u hu z hz
    exact Rules.ConstrainedForest.PT.Quotas.add Y _ (K.pre g) (c.pre g) _ (L.pre g)
      (fun i => d (g i)) (fun i => F (g i)) (hf.weaken g)
      (fun i => w (g i)) (hw.weaken g) u hu z hz
  apply Ok.congr _ (fun i => @Quotas.loop (A i) (B i) (d i) (F i) (w i) (s i))
  refine (hc.seq hn).foldl (f:=f) hs (Ok.nil _) @ht ?_
  intro i u v e
  have he : ∀ a ∈ u, a ∈ s i := by rw [e]; exact fun _ h => List.mem_append.mpr (.inl h)
  have hu : u.length ≤ (s i).length := by rw [e,List.length_append]; omega
  obtain ⟨q,hq,h⟩ := GridFor.arr (T i)
  have hm := @Quotas.mass (A i) (B i) (d i) (F i) (w i) q (t i) u
    (fun a ha x hx => h _ (List.mem_map.mpr ⟨x,List.mem_flatMap.mpr ⟨a,he a ha,hx⟩,rfl⟩))
  have hz := @Quotas.loop (A i) (B i) (d i) (F i) (w i) u
  change u.foldl (f i) [] = _ at hz
  rw [hz,hm.1]
  refine ⟨hu,?_⟩
  intro a ha
  obtain ⟨h₁,h₂⟩ := hm.2 a ha
  exact ⟨⟨q,hq.mono (Nat.le_add_right ..),h₂.mono (Nat.add_le_add_left hu _)⟩,he _ h₁⟩

abbrev Rules.ConstrainedForest.GreedyPort.issue := issueCost
pt_derive GreedyPort.draw
pt_derive GreedyPort.balance
end ConstrainedForest.PT

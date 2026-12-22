import PTIndex
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Reorderings, and scans that only discard entries. Only the original collection has to be materialized. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

theorem Ok.rearrange (c : Codec K) {xs : ∀ i, List (A i)}
    {f : ∀ i, A i → List (A i) → List (A i)}
    (h : Ok K.seq xs) (hf : Ok (K.arr (K.seq.arr K.seq)) f)
    (hl : ∀ i (s : List (A i)), (s.foldr (f i) []).length ≤ s.length)
    (hu : ∀ i (s : List (A i)), ∀ a ∈ s.foldr (f i) [], a ∈ s) :
    Ok K.seq (fun i => (xs i).foldr (f i) []) := by
  have hb := (Limited.of_read h.length).mul ((Limited.size c.seq h).add (.const X 1))
  refine Ok.foldr c.seq (hb.add (.const X 1)) ?_ h (Ok.nil _) @hf
  intro i t s e
  let a := (c.seq.enc i (xs i)).size
  have hr : (s.foldr (f i) []).length ≤ (xs i).length :=
    Nat.le_trans (hl i s) (by rw [e,List.length_append]; omega)
  refine Nat.le_trans (arr_le (c.enc i) _ a ?_) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _)
  intro x hx
  apply le_arr (c.enc i) (xs:=xs i)
  rw [e]
  exact List.mem_append.mpr (.inr (hu i s x hx))

def insertBy {α : Type} (ρ : α → Nat) (a : α) (xs : List α) :=
  (xs.filter fun x => decide (ρ x < ρ a)) ++ a :: xs.filter fun x => decide (ρ a ≤ ρ x)

pt_derive insertBy

theorem stableInsertion {α : Type} (ρ : α → Nat) (xs : List α) :
    xs.foldr (insertBy ρ) [] = Law.queue xs ρ := by
  unfold Law.queue
  let f := fun a b => decide (ρ a ≤ ρ b)
  have tr : ∀ a b c, f a b = true → f b c = true → f a c = true := by
    simp only [f,decide_eq_true_iff]; intros; omega
  have tot : ∀ a b, (f a b || f b a) = true := by
    simp only [f,Bool.or_eq_true,decide_eq_true_iff]; intros; omega
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨l,r,h1,h2,hl⟩ := List.mergeSort_cons tr tot a xs
    have ho := List.sorted_mergeSort tr tot (a::xs)
    rw [h1] at ho
    have hr := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1
    have e₁ : (l.filter fun x => decide (ρ x < ρ a))=l :=
      List.filter_eq_self.mpr (fun x hx => by simpa [f] using hl x hx)
    have e₂ : (r.filter fun x => decide (ρ a ≤ ρ x))=r := List.filter_eq_self.mpr hr
    have e₃ : (l.filter fun x => decide (ρ a ≤ ρ x))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨h,h'⟩ := List.mem_filter.mp hx
      have hh := hl x h
      simp [f,h'] at hh
    have e₄ : (r.filter fun x => decide (ρ x < ρ a))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨h,h'⟩ := List.mem_filter.mp hx
      exact Nat.not_lt.mpr (of_decide_eq_true (hr x h)) (of_decide_eq_true h')
    rw [List.foldr_cons,ih]
    change insertBy ρ a (xs.mergeSort f) = (a::xs).mergeSort f
    rw [h1,h2]
    simp only [insertBy,List.filter_append,e₁,e₂,e₃,e₄,List.append_nil,List.nil_append]

theorem sortStored (c : Codec K) {xs : ∀ i, List (A i)} {r : ∀ i, A i → Nat}
    (h : Ok K.seq xs) (hr : Ok (K.arr (kNat X)) r) :
    Ok K.seq (fun i => Law.queue (xs i) (r i)) := by
  have hf : Ok (K.arr (K.seq.arr K.seq)) (fun i => insertBy (r i)) := by
    intro Y u a ha Z v s hs
    have hw : Ok (K.pre u) a := ha
    exact Rules.ConstrainedForest.PT.insertBy Z _ (K.pre (u ∘ₚ v)) _ (hr.weaken (u ∘ₚ v))
      _ (hw.weaken v) _ hs
  apply (Ok.rearrange (f:=fun i => insertBy (r i)) c h @hf ?_ ?_).congr
  · intro i
    exact stableInsertion _ _
  · intro i s
    rw [stableInsertion,Law.queue,List.length_mergeSort]
    exact Nat.le_refl _
  · intro i s a ha
    rw [stableInsertion,Law.queue] at ha
    exact List.mem_mergeSort.mp ha

theorem Rules.ConstrainedForest.Law.queue (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (xs : ∀ i, List (A i)) (h : Ok K.seq xs)
    (r : ∀ i, A i → Nat) (hr : Ok (K.arr (kNat X)) r) :
    Ok K.seq (fun i => Law.queue (xs i) (r i)) := by
  let n := fun i => (xs i).length
  let w := fun i => (xs i).get
  have hw : Ok ((kFin X n).arr K) w := by
    intro Y f j hj
    exact h.2 f _ hj (fun i => (j i).isLt)
  let u := fun i j => r i (w i j)
  have hu : Ok ((kFin X n).arr (kNat X)) u := by
    intro Y f j hj
    exact hr f _ (hw f j hj)
  have hs := sortStored (r:=u) (Codec.fin X n) (Ok.finRange (n:=n) h.length) @hu
  apply (Ok.map (p:=w) hs @hw).congr
  intro i
  have he : (List.finRange (n i)).map (w i) = xs i := by
    apply List.ext_getElem <;> simp [w,n]
  unfold _root_.ConstrainedForest.Law.queue
  rw [List.map_mergeSort (s:=fun x y => decide (r i x ≤ r i y)) (by intros; rfl),he]
end ConstrainedForest.PT

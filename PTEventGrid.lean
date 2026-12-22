import PTGrowth
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Exact common-denominator bounds for an entire history, including all event durations. Each step costs three additional bits, independently of the incoming height. -/
open Instance BSet
variable {d k : Nat} {x : Rat} {I : Instance}

theorem OnGrid.sum {α : Type} {xs : List α} {f : α → Rat} (h : ∀ a ∈ xs, OnGrid d k (f a)) :
    OnGrid d (k+xs.length) (rs xs f) := by
  induction xs with
  | nil => simpa [rs] using OnGrid.zero d k
  | cons a s ih =>
    have he : rs (a::s) f = f a + rs s f := by simp [rs]
    rw [he,List.length_cons,← Nat.add_assoc]
    exact ((h a List.mem_cons_self).mono (Nat.le_add_right ..)).add
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem OnGrid.range {n : Nat} {f : Fin n → Rat} (h : ∀ a, OnGrid d k (f a)) :
    OnGrid d (k+n) (rs (List.finRange n) f) := by
  simpa only [List.length_finRange] using OnGrid.sum (xs:=List.finRange n) (f:=f) (fun a _ => h a)

theorem OnGrid.toggle (h : OnGrid d k x) (b : Bool) : OnGrid d k (x*ind b) := by
  cases b
  · rw [ind_false,Rat.mul_zero]; exact .zero .. 
  rw [ind_true,Rat.mul_one]; exact h

theorem OnGrid.subset {c : I.Point} (h : ∀ e, OnGrid d k (c e)) (F : I.Edges) :
    OnGrid d (k+I.m) (I.priceOf F c) := by
  apply OnGrid.range
  intro e
  rw [Rat.mul_comm]
  exact (h e).toggle _

namespace Growth
theorem durations (M : I.Edges) (s : I.EventState) (n : Nat) (h : ∀ e, OnGrid d k (s.d e)) :
    let t := I.simulate M n s
    t.1.length ≤ n ∧ ∃ a, Scale a (3*n) ∧
      (∀ e, OnGrid (d*a) (k+3*n) (t.2.d e)) ∧
       ∀ q ∈ t.1, OnGrid (d*a) (k+3*n) q.dt := by
  induction n generalizing s d k with
  | zero =>
    refine ⟨Nat.le_refl 0,1,Scale.one,?_,by simp [Instance.simulate]⟩
    simpa [Instance.simulate]
  | succ n ih =>
    rw [Instance.simulate]
    split
    · refine ⟨Nat.zero_le _,1,Scale.one.mono (Nat.zero_le _),?_,by simp⟩
      intro e
      rw [Nat.mul_one]
      exact (h e).mono (Nat.le_add_right ..)
    cases hz : s.choose M with
    | none =>
      refine ⟨Nat.zero_le _,1,Scale.one.mono (Nat.zero_le _),?_,by simp⟩
      intro e
      rw [Nat.mul_one]
      exact (h e).mono (Nat.le_add_right ..)
    | some e =>
      have hh : ∀ j, OnGrid (d*2) (k+3) ((s.after e).d j) :=
        fun j => (h j).adjust (h e) (I.rate_cases s.B e) (I.rate_cases s.B j)
      obtain ⟨hl,a,ha,hf,ht⟩ := ih _ hh
      refine ⟨Nat.succ_le_succ hl,2*a,(Scale.two.mul ha).mono (by omega),?_⟩
      rw [← Nat.mul_assoc,show k+3*(n+1)=k+3+3*n by omega]
      refine ⟨hf,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · change OnGrid _ _ (if s.d e=0 then 0 else s.d e/s.r e)
        split
        · exact .zero ..
        exact (((h e).overRate (I.rate_cases s.B e)).mono (show k+1≤k+3 by omega)).enlarge ha
      exact ht q hq
end Growth
end ConstrainedForest.PT

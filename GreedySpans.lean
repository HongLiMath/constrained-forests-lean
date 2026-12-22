import SeekGate
/-! Greedy selection of disjoint long spans, starting at an admissible gate. -/
set_option autoImplicit false
namespace ConstrainedForest
abbrev GatePair := Nat × Nat
def spanMass (S : List GatePair) := (S.map fun a => a.2-a.1).sum

def greedSpans (p : Nat → Bool) (m : Nat) : Nat → Nat → List GatePair
  | 0, _ => []
  | k+1, i =>
    match seekGate p (i+m) with
    | none => []
    | some j => (i,j) :: greedSpans p m k j

structure GoodSpans (p : Nat → Bool) (m i : Nat) (S : List GatePair) : Prop where
  spec : ∀ a ∈ S, i ≤ a.1 ∧ p a.1 = true ∧ p a.2 = true ∧
    a.1+m ≤ a.2 ∧ a.2 < a.1+m+10
  order : S.Pairwise (fun a b => a.2 ≤ b.1)

variable {p : Nat → Bool} {n i j m k : Nat}
theorem DenseGaps.select (h : DenseGaps n p) (hm : 0 < m) (hi : p i = true)
    (hk : n ≤ i+k) : GoodSpans p m i (greedSpans p m k i) ∧
    n ≤ i+spanMass (greedSpans p m k i)+m+11 := by
  induction k generalizing i with
  | zero =>
    rw [greedSpans]
    exact ⟨⟨by simp, by simp⟩,by omega⟩
  | succ k ih =>
    rw [greedSpans]
    cases he : seekGate p (i+m) with
    | none =>
      have hh : ¬ i+m+11 ≤ n := by
        intro hl
        obtain ⟨j,hj⟩ := h.seek (Nat.le_trans (h.range _ hi).1 (Nat.le_add_right i m)) hl
        simp [he] at hj
      exact ⟨⟨by simp,by simp⟩,by omega⟩
    | some j =>
      obtain ⟨ha,hb,hc⟩ := seek_yes he
      obtain ⟨hs,ht⟩ := ih hc (by omega)
      refine ⟨⟨?_,List.pairwise_cons.mpr ⟨fun a hx => (hs.spec a hx).1,hs.order⟩⟩,?_⟩
      · intro a hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨Nat.le_refl _,hi,hc,ha,hb⟩
        · have h' := hs.spec a hx
          exact ⟨by omega,h'.2⟩
      · simp only [spanMass,List.map_cons,List.sum_cons] at ht ⊢
        omega
end ConstrainedForest

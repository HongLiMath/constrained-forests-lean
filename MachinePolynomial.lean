import OracleMachine
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A small calculus of monotone polynomial bounds, with a final conversion to C (n+1)^k. -/
inductive Polynomial : (Nat → Nat) → Prop where
  | var : Polynomial (fun n => n)
  | const (c : Nat) : Polynomial (fun _ => c)
  | add {f g : Nat → Nat} : Polynomial f → Polynomial g → Polynomial (fun n => f n+g n)
  | mul {f g : Nat → Nat} : Polynomial f → Polynomial g → Polynomial (fun n => f n*g n)

namespace Polynomial
variable {f g : Nat → Nat}
theorem mono (h : Polynomial f) {i j : Nat} (hij : i ≤ j) : f i ≤ f j := by
  induction h with
  | var => exact hij
  | const => exact Nat.le_refl _
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b

theorem comp (h : Polynomial f) (p : Polynomial g) : Polynomial (fun n => f (g n)) := by
  induction h with
  | var => exact p
  | const => exact .const _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem power (h : Polynomial f) (k : Nat) : Polynomial (fun n => f n^k) := by
  induction k with
  | zero => simpa only [Nat.pow_zero] using (const 1)
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact ih.mul h

theorem metered (h : Polynomial f) (d : Nat) : Polynomial (fun n => fee d (f n)) :=
  (h.add (.const 1)).add ((h.add (.const 1)).power d)

theorem degree (h : Polynomial f) : ∃ c k : Nat, ∀ n, f n ≤ c*(n+1)^k := by
  induction h with
  | var => exact ⟨1,1,fun n => by simp⟩
  | const c => exact ⟨c,0,fun n => by simp⟩
  | add _ _ a b =>
    obtain ⟨c,k,hc⟩ := a
    obtain ⟨e,l,he⟩ := b
    refine ⟨c+e,k+l,?_⟩
    intro n
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (hc n) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right ..))))
      (Nat.le_trans (he n) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left ..))))
  | mul _ _ a b =>
    obtain ⟨c,k,hc⟩ := a
    obtain ⟨e,l,he⟩ := b
    refine ⟨c*e,k+l,?_⟩
    intro n
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (hc n) (he n)
end Polynomial
theorem fee_mono (d : Nat) {a b : Nat} (h : a ≤ b) : fee d a ≤ fee d b :=
  ((Polynomial.var).metered d).mono h

def charge (d spent result : Nat) := spent+fee d (spent+result)+result
theorem Polynomial.charged {f g : Nat → Nat} (a : Polynomial f) (b : Polynomial g) (d : Nat) :
    Polynomial (fun n => charge d (f n) (g n)) :=
  (a.add ((a.add b).metered d)).add b

namespace Bill
def total (v : Bill) := v.work+v.out.size
theorem output {v : Bill} {n : Nat} (h : v.total ≤ n) : v.out.size ≤ n :=
  Nat.le_trans (Nat.le_add_left ..) h
theorem spent {v : Bill} {n : Nat} (h : v.total ≤ n) : v.work ≤ n :=
  Nat.le_trans (Nat.le_add_right ..) h
theorem total_plus (v : Bill) (n : Nat) : (v.plus n).total=v.total+n := by
  simp only [plus,total]; omega
theorem make_bound (d : Nat) {w : Word} {op s r n : Nat} (hv : w.size ≤ r)
    (ht : op ≤ n) (hs : s ≤ n) : (make d w op s).total ≤ charge d n r :=
  Nat.add_le_add (Nat.add_le_add hs (fee_mono d (Nat.add_le_add ht hv))) hv
end Bill
end ConstrainedForest.PT

import MachinePolynomial
import MachineWords
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Uniform tabulation over a unary range. Each evaluation receives a copy of the input and one index. The result pays for each copy as well as the entire assembled table. -/
namespace Bill
theorem totals {s : List Bill} {m : Nat} (h : ∀ r ∈ s, r.total ≤ m) :
    (s.map work).sum ≤ s.length*m ∧ (pack (s.map out)).size ≤ s.length*(m+1)+1 := by
  induction s with
  | nil => simp [pack,Word.size]
  | cons x s ih =>
    obtain ⟨ha,hb⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have hw := spent (h x List.mem_cons_self)
    have ho := output (h x List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,pack,Word.size]
    omega

def tableLimit (d x n : Nat) (F : Nat → Nat) :=
  let a := x+n+2
  let r := F a+fee d a
  charge d (x+n+n*r) (n*(r+1)+1)

theorem table_poly {f g : Nat → Nat} (d : Nat) (h : Polynomial f) (p : Polynomial g) :
    Polynomial (fun n => tableLimit d n (f n) g) := by
  have ha := (Polynomial.var.add h).add (.const 2)
  have hr := (p.comp ha).add (ha.metered d)
  exact ((Polynomial.var.add h).add (h.mul hr)).charged ((h.mul (hr.add (.const 1))).add (.const 1)) d

theorem bundle_bound {n : Bill} {m : Nat} {F : Nat → Nat} {body : Word → Bill}
    (d : Nat) (x : Word) (hn : n.total ≤ m) (hp : Polynomial F)
    (h : ∀ w, (body w).total ≤ F w.size) :
    (bundle d x n body).total ≤ tableLimit d x.size m F := by
  let a := x.size+m+2
  let r := F a+fee d a
  have hl := Nat.le_trans n.out.asNat_size (output hn)
  let s := List.ofFn (fun j : Fin n.out.asNat => row d x body j.val)
  have hs : ∀ y ∈ s, y.total ≤ r := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    let v := Word.node x (.count j.val)
    have hv : v.size ≤ a := by simp only [v,Word.size,a]; omega
    change ((body v).plus (fee d v.size)).total ≤ r
    rw [total_plus]
    exact Nat.add_le_add (Nat.le_trans (h v) (hp.mono hv)) (fee_mono d hv)
  obtain ⟨hw,ho⟩ := totals hs
  have hlen : s.length ≤ m := by simpa [s] using hl
  apply make_bound
  · exact Nat.le_trans ho (Nat.add_le_add_right (Nat.mul_le_mul_right (r+1) hlen) 1)
  · have := output hn
    change x.size+n.out.size ≤ x.size+m+m*r
    omega
  · exact Nat.add_le_add (Nat.le_trans (spent hn) (Nat.le_add_left ..))
      (Nat.le_trans hw (Nat.mul_le_mul_right _ hlen))
end Bill
end ConstrainedForest.PT

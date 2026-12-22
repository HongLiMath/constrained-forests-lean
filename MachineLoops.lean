import MachinePolynomial
import MachineWords
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Every invocation of a loop body has a bounded input even when the program is run on malformed words. In particular the proof does not compose the body's polynomial with itself a variable number of times. -/
namespace Bill
set_option maxHeartbeats 1100000
variable {N B A b : Nat} {g : Nat → Nat} {a : Bill} {step : Word → Bill}

theorem trim_size (b : Nat) (v : Word) : (trim b v).size ≤ b+1 := by
  unfold trim
  split
  · omega
  · exact Nat.le_add_left ..

theorem keep_bound (d : Nat) (hb : b ≤ B) (ha : a.total ≤ A) :
    (keep d b a).total ≤ charge d (B+A) (B+1) :=
  make_bound d (Nat.le_trans (trim_size ..) (Nat.succ_le_succ hb))
    (Nat.add_le_add hb (output ha)) (Nat.le_trans (spent ha) (Nat.le_add_left ..))

theorem scan_size (d : Nat) (x : Word) (b : Nat) (a : Bill) (step : Word → Bill) (j : Nat) :
    (scan d x b a step j).out.size ≤ b+1 := by
  cases j with
  | zero => exact trim_size b _
  | succ j => exact trim_size b _

def stepLimit (d x N B : Nat) (g : Nat → Nat) :=
  let t := x+N+B+4
  charge d (B+g t) (B+1)+fee d t

theorem scan_bound (d : Nat) (x : Word) (hb : b ≤ B) (ha : a.total ≤ A)
    (hg : Polynomial g) (h : ∀ v, (step v).total ≤ g v.size)
    {j : Nat} (hj : j ≤ N) :
    (scan d x b a step j).total ≤
      charge d (B+A) (B+1)+j*stepLimit d x.size N B g := by
  induction j with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact keep_bound d hb ha
  | succ j ih =>
    have hc := ih (Nat.le_of_succ_le hj)
    let v := scan d x b a step j
    let u := Word.node x (.node (.count j) v.out)
    let t := x.size+N+B+4
    have hv : v.out.size ≤ b+1 := scan_size .. 
    have hu : u.size ≤ t := by simp only [u,Word.size,t]; omega
    have hw := keep_bound d hb (Nat.le_trans (h u) (hg.mono hu))
    have ht := fee_mono d hu
    change ((keep d b (step u)).plus (v.work+fee d u.size)).total ≤ _
    rw [total_plus,Nat.succ_mul]
    have hwk : v.work ≤ charge d (B+A) (B+1)+j*stepLimit d x.size N B g := spent hc
    have hk : (keep d b (step u)).total + fee d u.size ≤ stepLimit d x.size N B g :=
      Nat.add_le_add hw ht
    omega

def loopLimit (d x N B A : Nat) (g : Nat → Nat) :=
  charge d (B+A) (B+1)+N*stepLimit d x N B g+(N+B)

theorem loop_poly {n b a : Nat → Nat} (d : Nat) (hn : Polynomial n) (hb : Polynomial b)
    (ha : Polynomial a) (hg : Polynomial g) :
    Polynomial (fun x => loopLimit d x (n x) (b x) (a x) g) := by
  have ht := ((Polynomial.var.add hn).add hb).add (.const 4)
  have hs := ((hb.add (hg.comp ht)).charged (hb.add (.const 1)) d).add (ht.metered d)
  exact (((hb.add ha).charged (hb.add (.const 1)) d).add (hn.mul hs)).add (hn.add hb)

theorem loop_bound {n lim : Bill} (d : Nat) (x : Word)
    (hn : n.total ≤ N) (hb : lim.total ≤ B) (ha : a.total ≤ A)
    (hg : Polynomial g) (h : ∀ v, (step v).total ≤ g v.size) :
    (repeatBounded d x n lim a step).total ≤ loopLimit d x.size N B A g := by
  have hlen := Nat.le_trans n.out.asNat_size (output hn)
  have hcap := Nat.le_trans lim.out.asNat_size (output hb)
  have hu := scan_bound d x hcap ha hg h hlen
  rw [repeatBounded,total_plus]
  exact Nat.add_le_add (Nat.le_trans hu (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _))
    (Nat.add_le_add (spent hn) (spent hb))
end Bill
end ConstrainedForest.PT

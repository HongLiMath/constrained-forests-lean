import Levels
/-! Interchange of trail charges and threshold charges. -/
set_option autoImplicit false
namespace ConstrainedForest
open Off Kruskal
namespace Kruskal
variable {n : Nat} {P : BSet (Fin n)} {d : Table n} {B : Group n} {qs : Log n}
theorem Chain.delta_sum (h : Chain P d B qs) (a b : Fin n)
    {f : Rat → Rat} (hf : f 0 = 0) :
    rs qs (fun q => f q.p * q.delta a b) = f (first a b qs) := by
  induction h with
  | stop => exact hf.symm
  | @step q qs _ ht ih =>
    rw [rs_cons,ih,Merge.delta,first]
    cases he : q.B.cell a b with
    | true =>
      have hn : q.next.cell a b = true := q.B.refines_join _ _ _ _ he
      rw [ht.first_zero hn,hn,if_pos rfl,hf]
      grind
    | false =>
      cases hn : q.next.cell a b with
      | true => rw [ht.first_zero hn,hf]; simp; grind
      | false => simp; grind
end Kruskal
namespace Off.Wire
variable {n m : Nat}
def levelPrice (P : BSet (Fin n)) (d : Table n) (p : Wire n m) : Rat :=
  match p.src,p.dst with
  | some x,some y => bott P d x y
  | _,_ => 0

theorem charge_sum (P : BSet (Fin n)) (d : Table n) (p : Wire n m)
    {f : Rat → Rat} (hf : f 0 = 0) :
    rs (Kruskal.run P d) (fun q => f q.p*q.increase p) = f (levelPrice P d p) := by
  obtain ⟨x,y,z⟩ := p
  cases x <;> cases y <;> simp only [Merge.increase,levelPrice,hf,Rat.mul_zero,rs_zero,bott_eq]
  exact (Kruskal.run_spec P d).delta_sum _ _ hf
end Off.Wire

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem)
def bill (d : Table I.n) (f : Rat → Rat) :=
  I.copySize * rs H.G (fun p => f (Wire.levelPrice H.P d p))
def gaps (d : Table I.n) (f : Rat → Rat) :=
  increments H.excess f 0 (run H.P d)

theorem interchange (d : Table I.n) {f : Rat → Rat} (hf : f 0 = 0) :
    H.bill d f = rs (run H.P d) (fun q => f q.p*H.newly q) := by
  have he : (fun p : Wire I.n I.m => f (Wire.levelPrice H.P d p)) =
      fun p => rs (run H.P d) (fun q => f q.p*q.increase p) :=
    funext (fun p => (Wire.charge_sum H.P d p hf).symm)
  rw [bill,he,rs_swap H.G (run H.P d) (fun p q => f q.p*q.increase p),← rs_smul]
  apply rs_congr
  intro q _
  rw [rs_smul,newly,← Rat.mul_assoc,Rat.mul_comm I.copySize, Rat.mul_assoc]

theorem move_sum (d : Table I.n) {f : Rat → Rat} (hf : f 0 = 0) :
    rs (run H.P d) (fun q => f q.p*(H.excess q.B-H.excess q.next)) =
      2*(H.bill d f - rs (run H.P d) (fun q => f q.p)) := by
  rw [H.interchange d hf,← rs_sub,← rs_smul]
  apply rs_congr
  intro q hq
  rw [H.excess_move ((run_spec H.P d).valid q hq)]
  exact (show ∀ x y : Rat, x*(2*(y-1)) = 2*(x*y-x) by intros; grind) _ _
end Instance.TrailSystem
end ConstrainedForest

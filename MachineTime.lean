import MachinePrimitive
import MachineTables
import MachineLoops
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A numerical polynomial bound on every program, uniform in the value oracle. This is an upper bound even on words which do not encode a valid instance. -/
set_option maxHeartbeats 1400000
theorem Polynomial.unary : Polynomial unaryBound :=
  ((Polynomial.const 20).mul .var).add (.const 20)
theorem Polynomial.binary : Polynomial binaryBound :=
  let p := Polynomial.var.add (.const 4)
  (((Polynomial.const 2).mul (p.mul p)).add ((Polynomial.const 20).mul .var)).add (.const 30)

def Metered (F : Oracle → Word → Bill) :=
  ∃ f, Polynomial f ∧ ∀ ω x, (F ω x).total ≤ f x.size
namespace Metered
variable {F G : Oracle → Word → Bill} {g : Nat → Nat}

theorem map (d : Nat) (u : Oracle → Word → Word) (h : Metered F) (hg : Polynomial g)
    (hu : ∀ ω v, (u ω v).size ≤ g v.size) :
    Metered (fun ω x => Bill.map d (u ω) (F ω x)) := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨_,hf.charged (hg.comp hf) d,?_⟩
  intro ω x
  have hv := Bill.output (h ω x)
  exact Bill.make_bound d (Nat.le_trans (hu ω _) (hg.mono hv)) hv (Bill.spent (h ω x))

theorem join (d : Nat) (u : Word → Word → Word) (h : Metered F) (k : Metered G) (hg : Polynomial g)
    (hu : ∀ v w, (u v w).size ≤ g (v.size+w.size)) :
    Metered (fun ω x => Bill.join d u (F ω x) (G ω x)) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,k⟩ := k
  refine ⟨_,(hp.add hq).charged (hg.comp (hp.add hq)) d,?_⟩
  intro ω x
  have hv := Nat.add_le_add (Bill.output (h ω x)) (Bill.output (k ω x))
  exact Bill.make_bound d (Nat.le_trans (hu _ _) (hg.mono hv)) hv
    (Nat.add_le_add (Bill.spent (h ω x)) (Bill.spent (k ω x)))
end Metered

theorem Program.metered (p : Program) (d : Nat) : Metered (fun ω x => p.run d ω x) := by
  induction p with
  | input =>
    exact ⟨_,(Polynomial.const 0).charged .var d,fun _ _ =>
      Bill.make_bound d (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
  | lit w =>
    exact ⟨_,(Polynomial.const 0).charged (.const w.size) d,fun _ _ =>
      Bill.make_bound d (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩
  | comp p q a b =>
    obtain ⟨f,hf,a⟩ := a
    obtain ⟨g,hg,b⟩ := b
    refine ⟨_,(hg.comp hf).add hf,?_⟩
    intro ω x
    simp only [Program.run,Bill.total_plus]
    exact Nat.add_le_add (Nat.le_trans (b ω _) (hg.mono (Bill.output (a ω x)))) (Bill.spent (a ω x))
  | left p h => exact h.map d (fun _ => Word.left) .var (fun _ => Word.left_size)
  | right p h => exact h.map d (fun _ => Word.right) .var (fun _ => Word.right_size)
  | pair p q a b =>
    exact a.join d Word.node b (.add .var (.const 1)) (fun _ _ => Nat.le_refl _)
  | unary u p a => exact a.map d (fun _ => u.act) .unary (fun _ => u.bound)
  | binary u p q a b => exact a.join d u.act b .binary u.bound
  | query p h =>
    exact h.map d (fun ω v => .flag (ω v.bits)) (.const 2) (fun _ _ => Nat.le_refl _)
  | branch p q r a b c =>
    obtain ⟨f,hf,a⟩ := a
    obtain ⟨g,hg,b⟩ := b
    obtain ⟨l,hl,c⟩ := c
    refine ⟨_,(hg.add hl).add hf,?_⟩
    intro ω x
    simp only [Program.run,Bill.total_plus]
    apply Nat.add_le_add _ (Bill.spent (a ω x))
    split
    · exact Nat.le_trans (b ω x) (Nat.le_add_right ..)
    exact Nat.le_trans (c ω x) (Nat.le_add_left ..)
  | tab p q a b =>
    obtain ⟨f,hf,a⟩ := a
    obtain ⟨g,hg,b⟩ := b
    exact ⟨_,Bill.table_poly d hf hg,fun ω x => Bill.bundle_bound d x (a ω x) hg (b ω)⟩
  | loop p q r t a b c e =>
    obtain ⟨f,hf,a⟩ := a
    obtain ⟨g,hg,b⟩ := b
    obtain ⟨l,hl,c⟩ := c
    obtain ⟨j,hj,e⟩ := e
    exact ⟨_,Bill.loop_poly d hf hg hl hj,fun ω x =>
      Bill.loop_bound d x (a ω x) (b ω x) (c ω x) hj (e ω)⟩

def PolynomialTime (p : Program) :=
  ∀ d, ∃ C k : Nat, ∀ (ω : Oracle) (x : Word),
    (p.run d ω x).work + (p.run d ω x).out.size ≤ C*(x.size+1)^k

theorem Program.time (p : Program) : PolynomialTime p := by
  intro d
  obtain ⟨f,hf,h⟩ := p.metered d
  obtain ⟨c,k,hc⟩ := hf.degree
  exact ⟨c,k,fun ω x => Nat.le_trans (h ω x) (hc _)⟩
#print axioms Program.time
end ConstrainedForest.PT

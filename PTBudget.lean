import PTBoxes
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The budget loop has linear bit growth. The trial counter is converted to unary only behind the large-instance gate. -/
def factor (g : Rat) := (10+g)/10
def opening (a : Rat) := a/2
def revise (g a b : Rat) :=
  let u := (10+g)*b/10
  if a ≤ u then a else u

pt_derive factor
pt_derive opening
pt_derive revise

theorem budgetScale (g a : Rat) (k : Nat) :
    let l := rsize a+1+k*rsize (factor g)
    ∃ d, Scale d l ∧ OnGrid d l (budget g a k) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,budget]
    exact ⟨_,(Scale.den a).mul Scale.two,(OnGrid.self a).half⟩
  | succ k ih =>
    obtain ⟨d,hd,hh⟩ := ih
    simp only [Nat.succ_mul,← Nat.add_assoc,budget.eq_2]
    split
    · exact ⟨_,(Scale.den a).mono (by omega),(OnGrid.self a).mono (by omega)⟩
    rw [show (10+g)*budget g a k/10 = budget g a k*factor g from by
      rw [factor,Rat.div_def,Rat.div_def,← Rat.mul_assoc,Rat.mul_comm (budget g a k)]]
    exact ⟨_,hd.mul (Scale.den _),hh.mul (OnGrid.self _)⟩

theorem Rules.ConstrainedForest.budget (X : Scope) (g : X.dom → Rat) (hg : WQ X g)
    (a : X.dom → Rat) (ha : WQ X a) (k : X.dom → Nat) (hk : WI X k) :
    WQ X (fun i => _root_.ConstrainedForest.budget (g i) (a i) (k i)) := by
  have hf := Rules.ConstrainedForest.PT.factor X g hg
  have hn : Limited X (fun i => rsize (a i)+1+k i*rsize (factor (g i))) :=
    ((Limited.size (Codec.rat X) ha).add (.const X 1)).add
      ((Limited.of_read hk).mul (Limited.size (Codec.rat X) hf))
  refine (FitsOn.grid hn).iterate (fun i => _root_.ConstrainedForest.budget (g i) (a i))
    hk ?_ (Rules.ConstrainedForest.PT.opening X a ha) ?_
  · intro i j hj
    obtain ⟨d,hd,hh⟩ := budgetScale (g i) (a i) j
    have h := Nat.add_le_add_left (Nat.mul_le_mul_right (rsize (factor (g i))) hj) (rsize (a i)+1)
    exact ⟨_,hd.mono h,hh.mono h⟩
  intro Y f j _ _ h
  have hr := Rules.ConstrainedForest.PT.revise Y _ (hg.pull f) _ (ha.pull f) _ h
  exact hr.congr fun i => by simp only [revise,_root_.ConstrainedForest.budget.eq_2]

def cappedOutput (I : Instance) (M : I.Methods) (g : Rat) :=
  let m := (I.m:Rat)
  let l := min (16*m*m/(margin g*margin g)).floor.toNat (1936*I.N*I.N*I.N) + 1
  if M.seed.value = 0 then M.seed
  else if (I.N:Rat)*(g*g) < 1 then M.seed
  else I.best M.seed (fun j => M.attempt (budget g M.seed.value j) l) (10*I.N)

pt_derive cappedOutput
def outputGain (I : Instance) (M : I.Methods) := I.output M gain

theorem capped_eq (I : Instance) (M : I.Methods) (g : Rat) (hg : 0 < g) (hs : 10*g ≤ 1) :
    cappedOutput I M g = I.output M g := by
  unfold cappedOutput Instance.output
  dsimp only
  split
  · rfl
  split
  · rfl
  next h =>
    have hl := queries_polynomial (m:=I.m) hg hs I.size_pos (by unfold Instance.N; omega)
      (Rat.not_lt.mp h)
    unfold queryLimit at hl
    rw [Nat.min_eq_left (Nat.le_of_succ_le_succ hl)]
    rfl

theorem cappedGain (I : Instance) (M : I.Methods) : cappedOutput I M gain = outputGain I M :=
  capped_eq I M gain gain_bounds.1 gain_bounds.2.1

pt_via outputGain using cappedGain
end ConstrainedForest.PT

import Rows
/-! Third row family for disjoint nonzero parts with arbitrary background.
Each selected incompatible edge is charged to a part of degree at least 2. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet

theorem union_cross {I : Instance} {S T : I.Cut} {e : Fin I.m}
    (h : I.crosses e (cup S T)) : I.cutBit S e = true ∨ I.cutBit T e = true := by
  rw [cutBit_iff,cutBit_iff]
  unfold crosses cup at *
  by_cases hs : S (I.left e) = S (I.right e)
  · right
    intro ht
    exact h (by rw [hs,ht])
  · exact Or.inl hs

namespace Packing
variable {I : Instance} {l : Nat} (P : I.Packing l)

def bad (e : Fin I.m) : Bool :=
  (List.finRange l).any (fun i =>
    (List.finRange l).any (fun j =>
      !(i == j) && P.part i (I.left e) && P.part j (I.right e) &&
        I.f (cup (P.part i) (P.part j))))

theorem bad_iff {e : Fin I.m} : P.bad e = true ↔
    ∃ i j, i ≠ j ∧ P.part i (I.left e) = true ∧ P.part j (I.right e) = true ∧
      I.f (cup (P.part i) (P.part j)) = true := by
  simp [bad,List.any_eq_true,mem_all,and_assoc]

theorem bad_pair {e : Fin I.m} (h : P.bad e = true) :
    ∃ i j, i ≠ j ∧ I.cutBit (P.part i) e = true ∧ I.cutBit (P.part j) e = true ∧
      ¬I.crosses e (cup (P.part i) (P.part j)) ∧
      I.f (cup (P.part i) (P.part j)) = true := by
  obtain ⟨i,j,hne,hi,hj,hij⟩ := P.bad_iff.mp h
  have h₁ : P.part j (I.left e) = false := by
    cases hx : P.part j (I.left e) with
    | false => rfl
    | true => exact False.elim (hne (P.unique i j _ hi hx))
  have h₂ : P.part i (I.right e) = false := by
    cases hx : P.part i (I.right e) with
    | false => rfl
    | true => exact False.elim (hne (P.unique i j _ hx hj))
  refine ⟨i,j,hne,?_,?_,?_,hij⟩
  · simp [cutBit,hi,h₂]
  · simp [cutBit,hj,h₁]
  · simp [crosses,cup,hi,hj]

theorem bad_num {e : Fin I.m} (h : P.bad e = true) : P.num e = 2 := by
  obtain ⟨i,j,hne,hi,hj,_⟩ := P.bad_pair h
  have h2 := rs_two hne (f:=fun u => ind (I.cutBit (P.part u) e)) (fun _ => ind_nonneg _)
  dsimp only at h2
  rw [hi,hj,ind_true,← P.num_cast] at h2
  have h3 : ((2:Nat):Rat) ≤ (P.num e:Rat) := by grind
  exact Nat.le_antisymm (P.num_le e) (Rat.natCast_le_natCast.mp h3)

def coef (e : Fin I.m) : Nat := 2*P.num e-bit (P.bad e)

theorem coefficients (e : Fin I.m) :
    P.coef e = 0 ∨ P.coef e = 2 ∨ P.coef e = 3 ∨ P.coef e = 4 := by
  have h := P.num_le e
  unfold coef bit
  cases he : P.bad e with
  | false => simp; omega
  | true => rw [P.bad_num he]; decide

theorem coef_cast (e : Fin I.m) :
    (P.coef e:Rat) = 2*(P.num e:Rat)-ind (P.bad e) := by
  unfold coef
  cases he : P.bad e with
  | false => simp [bit,Rat.natCast_mul]; grind
  | true => rw [P.bad_num he]; decide +kernel

theorem second_incidence {F : I.Edges} (hf : I.feasible F) {e : Fin I.m}
    (he : F e = true) (hb : P.bad e = true) :
    ∃ i, I.cutBit (P.part i) e = true ∧ 2 ≤ I.degree F (P.part i) := by
  obtain ⟨i,j,_,hi,hj,hn,hij⟩ := P.bad_pair hb
  obtain ⟨d,hd,hc⟩ := hf _ hij
  have hne : e ≠ d := by intro heq; subst d; exact hn hc
  rcases union_cross hc with h | h
  · exact ⟨i,hi,I.degree_ge_two he hd hne hi h⟩
  · exact ⟨j,hj,I.degree_ge_two he hd hne hj h⟩

def charge (F : I.Edges) (i : Fin l) (e : Fin I.m) : Rat :=
  if 2 ≤ I.degree F (P.part i) then ind (F e)*ind (I.cutBit (P.part i) e) else 0

theorem charge_nonneg (F : I.Edges) (i : Fin l) (e : Fin I.m) :
    0 ≤ P.charge F i e := by
  unfold charge
  split
  · exact Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)
  · exact Rat.le_refl

theorem pay_edge {F : I.Edges} (hf : I.feasible F) (e : Fin I.m) :
    ind (F e)*ind (P.bad e) ≤ rs (List.finRange l) (fun i => P.charge F i e) := by
  have z := rs_nonneg (xs:=List.finRange l) (f:=fun i => P.charge F i e)
    (fun i _ => P.charge_nonneg F i e)
  by_cases h : F e = true ∧ P.bad e = true
  · obtain ⟨i,hc,hd⟩ := P.second_incidence hf h.1 h.2
    have hh := rs_ge (xs:=List.finRange l) (f:=fun j => P.charge F j e)
      (fun j _ => P.charge_nonneg F j e) (mem_all i)
    have hp : P.charge F i e = 1 := by simp [charge,hd,h.1,hc]
    dsimp only at hh
    rw [hp] at hh
    simpa [h.1,h.2] using hh
  · cases hx : F e <;> cases hy : P.bad e <;> simp <;> grind

theorem pay_part {F : I.Edges} (hf : I.feasible F) (i : Fin l) :
    rs (List.finRange I.m) (P.charge F i) ≤ 2*I.degree F (P.part i)-2 := by
  have h := I.degree_ge_one hf (P.required i)
  by_cases hd : 2 ≤ I.degree F (P.part i)
  · have eq : rs (List.finRange I.m) (P.charge F i) = I.degree F (P.part i) := by
      unfold degree
      apply rs_congr
      intro e _
      simp only [charge,hd,if_true]
    rw [eq]
    grind
  · have eq : rs (List.finRange I.m) (P.charge F i) = 0 :=
      rs_eq_zero (by intro e _; simp [charge,hd])
    rw [eq]
    grind

theorem charge_total {F : I.Edges} (hf : I.feasible F) :
    rs (List.finRange I.m) (fun e => ind (F e)*ind (P.bad e)) ≤
      2*rs (List.finRange I.m) (fun e => ind (F e)*(P.num e:Rat))-2*(l:Rat) := by
  have ha := rs_mono_fin (P.pay_edge hf)
  have hb := rs_mono_fin (P.pay_part hf)
  rw [rs_swap (f:=P.charge F),rs_sub,rs_smul,rs_const,List.length_finRange,P.degree_sum] at hb
  rw [Rat.mul_comm 2 (l:Rat)]
  exact Rat.le_trans ha hb

def incompat (hl : 0 < l) : I.Row where
  coeff := P.coef
  rhs := 2*l
  small := by intro e; have := P.coefficients e; omega
  positive := by omega

theorem dot_identity (hl : 0 < l) (x : I.Point) :
    (P.incompat hl).dot x =
      2*rs (List.finRange I.m) (fun e => x e*(P.num e:Rat))-
        rs (List.finRange I.m) (fun e => x e*ind (P.bad e)) := by
  rw [← rs_smul,← rs_sub]
  apply rs_congr
  intro e _
  simp only [incompat,P.coef_cast]
  grind

theorem incompat_valid (hl : 0 < l) : (P.incompat hl).Valid := by
  intro F hf
  rw [P.dot_identity]
  have h := P.charge_total hf
  simp only [integral,incompat,Rat.natCast_mul,Rat.natCast_ofNat]
  grind
end Packing

variable (I : Instance)
/-- Only the three families actually used by the algorithm. -/
inductive PaperRow : I.Row → Prop where
  | cut (S : I.Cut) (h : I.f S = true) : PaperRow (I.cutRow S)
  | triple (P : I.Packing 3) : PaperRow P.triple
  | incompat {l : Nat} (P : I.Packing l) (hl : 0 < l) : PaperRow (P.incompat hl)

theorem paper_valid {r : I.Row} (h : I.PaperRow r) : r.Valid := by
  cases h with
  | cut _ h => exact I.cutRow_valid h
  | triple P => exact P.triple_valid
  | incompat P hl => exact P.incompat_valid hl

end ConstrainedForest.Instance

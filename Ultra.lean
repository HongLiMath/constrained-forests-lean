import KruskalCut
/-! The first level connecting a pair is its ultrametric price. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat}
def first (a b : Fin n) : Log n → Rat
  | [] => 0
  | q::qs => if q.B.cell a b then 0 else if q.next.cell a b then q.p else first a b qs

def bott (P : BSet (Fin n)) (d : Table n) : Table n :=
  tab fun a => tab fun b => first a b (run P d)
@[simp] theorem bott_eq (P : BSet (Fin n)) (d : Table n) (a b : Fin n) :
    bott P d a b = first a b (run P d) := by simp [bott]

namespace Chain
variable {P : BSet (Fin n)} {d : Table n} {B : Group n} {qs : Log n} (h : Chain P d B qs)
include h
theorem first_zero {a b : Fin n} (he : B.cell a b = true) : first a b qs = 0 := by
  cases h with
  | stop => rfl
  | step => simp [first,he]

theorem attains {a b : Fin n} (ha : P a = true) (hb : P b = true)
    (he : B.cell a b = false) : ∃ q ∈ qs, first a b qs = q.p ∧
      q.B.cell a b = false ∧ q.next.cell a b = true := by
  induction h with
  | stop hf =>
    have := hf a b ha hb
    grind
  | @step q qs hl ht ih =>
    cases hc : q.next.cell a b with
    | true => exact ⟨q,List.mem_cons_self,by simp [first,he,hc],he,hc⟩
    | false =>
      obtain ⟨p,hp,h1,h2⟩ := ih hc
      exact ⟨p,List.mem_cons_of_mem _ hp,by simp [first,he,hc,h1],h2⟩

theorem first_ge {a b : Fin n} (ha : P a = true) (hb : P b = true)
    (he : B.cell a b = false) {r : Rat}
    (hr : ∀ x y, P x = true → P y = true → B.cell x y = false → r ≤ d x y) :
    r ≤ first a b qs := by
  obtain ⟨q,hq,he',_⟩ := h.attains ha hb he
  rw [he']
  exact h.lower hr q hq

theorem threshold_iff {a b : Fin n} (ha : P a = true) (hb : P b = true)
    {s : Rat} (hs : 0 < s) : (prefixAt s B qs).cell a b = true ↔ first a b qs < s := by
  induction h with
  | stop hf =>
    rw [prefixAt,hf a b ha hb,first]
    exact iff_of_true rfl hs
  | @step q qs hl ht ih =>
    have h0 : q.B.cell a b = true → q.next.cell a b = true := q.B.refines_join _ _ _ _
    rw [prefixAt,first]
    split
    next hc =>
      rw [ih]
      split
      next he => rw [ht.first_zero (h0 he)]
      split
      next he => rw [ht.first_zero he]; exact iff_of_true hs hc
      exact Iff.rfl
    next hc =>
      split
      next he => exact iff_of_true he hs
      next he =>
        refine iff_of_false he ?_
        split
        · exact hc
        next hn =>
          apply Rat.not_lt.mpr
          apply ht.first_ge ha hb (by simpa using hn)
          intro x y hx hy hxy
          have hk : q.B.cell x y = false := by
            cases hw : q.B.cell x y with
            | false => rfl
            | true =>
              have hv : q.next.cell x y = true := q.B.refines_join _ _ _ _ hw
              rw [hxy] at hv
              contradiction
          exact Rat.le_trans (Rat.not_lt.mp hc) (hl.min _ _ hx hy hk)
end Chain

variable {P : BSet (Fin n)} {d : Table n} {a b c : Fin n}

theorem bott_nonneg (hn : Nonneg P d) (ha : P a = true) (hb : P b = true) : 0 ≤ bott P d a b := by
  rw [bott_eq]
  have h := run_spec P d
  cases he : (start n).cell a b with
  | true => rw [h.first_zero he]; exact Rat.le_refl
  | false => exact h.first_ge ha hb he (fun x y hx hy _ => hn x y hx hy)

theorem bott_self (P : BSet (Fin n)) (d : Table n) (a : Fin n) : bott P d a a = 0 := by
  rw [bott_eq]
  exact (run_spec P d).first_zero ((start n).refl _)

theorem level_iff (d : Table n) (ha : P a = true) (hb : P b = true)
    {s : Rat} (hs : 0 < s) : (level P d s).cell a b = true ↔ bott P d a b < s := by
  rw [bott_eq]
  exact (run_spec P d).threshold_iff ha hb hs

theorem level_link (ha : P a = true) (hb : P b = true) {s : Rat} (he : d a b < s) :
    (level P d s).cell a b = true := by
  let C := level P d s
  have h := (level_free P d s _).mp (C.stable_cell a) _ _ ha hb he
  exact h.symm.trans (C.refl a)

theorem bott_le (hn : Nonneg P d) (ha : P a = true) (hb : P b = true) :
    bott P d a b ≤ d a b := by
  apply Rat.not_lt.mp
  intro h
  have := (level_iff d ha hb (le_lt (hn a b ha hb) h)).mp (level_link ha hb h)
  exact (Rat.not_lt.mpr Rat.le_refl) this

theorem bott_sym (hn : Nonneg P d) (ha : P a = true) (hb : P b = true) :
    bott P d a b = bott P d b a := by
  have he : ∀ i j, P i = true → P j = true → bott P d i j ≤ bott P d j i := by
    intro i j hi hj
    apply Rat.not_lt.mp
    intro h
    have hs := le_lt (bott_nonneg hn hj hi) h
    have hh := (level_iff d hj hi hs).mpr h
    have := (level_iff d hi hj hs).mp ((level _ _ _).symm hh)
    exact (Rat.not_lt.mpr Rat.le_refl) this
  exact Rat.le_antisymm (he a b ha hb) (he b a hb ha)

theorem ultra (hn : Nonneg P d) (ha : P a = true) (hb : P b = true)
    (hc : P c = true) : bott P d a c ≤ bott P d a b ∨ bott P d a c ≤ bott P d b c := by
  by_cases h1 : bott P d a c ≤ bott P d a b
  · exact .inl h1
  apply Or.inr
  apply Rat.not_lt.mp
  intro h2
  have hs := le_lt (bott_nonneg hn hb hc) h2
  have he := (level P d _).trans ((level_iff d ha hb hs).mpr (Rat.not_le.mp h1))
    ((level_iff d hb hc hs).mpr h2)
  exact (Rat.not_lt.mpr Rat.le_refl) ((level_iff d ha hc hs).mp he)

end ConstrainedForest.Kruskal

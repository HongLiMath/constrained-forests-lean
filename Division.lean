import FineColors
/-! Finite partitions and mergers. Subsets are stored as arrays of
bits. Uniqueness is extensional, including on unused vertex indices. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal
variable {n : Nat} {B A C : Mask n} {xs : List (Mask n)}
def Live (B : Mask n) := ∃ x, B x = true
structure Division (B : Mask n) (xs : List (Mask n)) : Prop where
  unique : xs.Nodup
  live : ∀ A ∈ xs, Live A
  below : ∀ A ∈ xs, sub A B
  covers : ∀ x, B x = true → ∃ A ∈ xs, A x = true
  separate : ∀ A ∈ xs, ∀ C ∈ xs, ∀ x, A x = true → C x = true → A = C

namespace Division
variable (h : Division B xs)
include h
theorem disjoint (ha : A ∈ xs) (hc : C ∈ xs) (he : A ≠ C) : disj A C := by
  exact fun x hx => Bool.eq_false_iff.mpr fun hy => he (h.separate _ ha _ hc x hx hy)
theorem count (x : Fin n) : rs xs (fun A => ind (A x)) = ind (B x) := by
  cases hx : B x with
  | false =>
    apply rs_eq_zero
    intro A ha
    have h0 := Bool.eq_false_iff.mpr (fun hz => Bool.noConfusion ((h.below _ ha x hz).symm.trans hx))
    simp [h0]
  | true =>
    obtain ⟨A,ha,he⟩ := h.covers x hx
    rw [rs_single h.unique ha]
    · rw [he]
    · intro C hc hd
      simp [h.disjoint ha hc (Ne.symm hd) x he]
theorem sum_mass : rs xs mass = mass B := by
  unfold mass
  rw [rs_swap xs (List.finRange n) (fun A i => ind (A i))]
  exact rs_congr fun i _ => h.count i
theorem arity {x y : Fin n} (hx : B x = true) (hy : B y = true)
    (he : ∀ A ∈ xs, A x = true → A y = true → False) : 2 ≤ xs.length := by
  obtain ⟨A,ha,he'⟩ := h.covers _ hx
  obtain ⟨C,hc,hf⟩ := h.covers _ hy
  have hn : A ≠ C := by rintro rfl; exact he _ ha he' hf
  cases xs with
  | nil => simp at ha
  | cons D ds =>
    cases ds with
    | nil => simp at ha hc; exact False.elim (hn (ha.trans hc.symm))
    | cons => simp
theorem other (hh : 2 ≤ xs.length) (ha : A ∈ xs) : ∃ C ∈ xs, C ≠ A := by
  have hn := h.unique
  cases xs with
  | nil => simp at ha
  | cons D ds =>
    cases ds with
    | nil => simp at hh
    | cons E es =>
      by_cases he : D = A
      · exact ⟨E,by simp,by
          intro he'
          exact (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (.inl (he.trans he'.symm)))⟩
      · exact ⟨D,List.mem_cons_self,he⟩
theorem smaller (hh : 2 ≤ xs.length) (ha : A ∈ xs) : card A < card B := by
  obtain ⟨C,hc,hd⟩ := h.other hh ha
  obtain ⟨x,hx⟩ := h.live C hc
  exact card_strict (h.below _ ha) (h.below _ hc x hx) (h.disjoint hc ha hd x hx)
theorem rank_sum (D : Group n)
    (he : ∀ A ∈ xs, ∀ C ∈ xs, ∀ x y, A x = true → C y = true → D.cell x y = true → A = C) :
    rs xs D.rank = D.rank B := by
  unfold Blocks.rank mass
  rw [rs_swap xs (List.finRange n) (fun A i => ind (D.onto A i))]
  apply rs_congr
  intro i _
  cases hi : D.onto B i with
  | false =>
    apply rs_eq_zero
    intro A ha
    have h0 : D.onto A i = false := by
      apply Bool.eq_false_iff.mpr
      intro h1
      obtain ⟨x,hx,hr⟩ := D.onto_iff.mp h1
      exact Bool.noConfusion (hi.symm.trans (D.onto_iff.mpr ⟨x,h.below A ha _ hx,hr⟩))
    simp [h0]
  | true =>
    obtain ⟨x,hx,hr⟩ := D.onto_iff.mp hi
    obtain ⟨A,ha,hx'⟩ := h.covers _ hx
    rw [rs_single h.unique ha]
    · rw [D.onto_iff.mpr ⟨x,hx',hr⟩]
    · intro C hc hd
      have h0 : D.onto C i = false := by
        apply Bool.eq_false_iff.mpr
        intro h1
        obtain ⟨y,hy,hs⟩ := D.onto_iff.mp h1
        exact hd (he C hc A ha y x hy hx' (D.rep_eq.mp (hs.trans hr.symm)))
      simp [h0]
end Division

structure Branch (n : Nat) where
  top : Mask n
  kids : List (Mask n)
  p : Rat

abbrev Book (n : Nat) := List (Branch n)

structure Branch.Legal (q : Branch n) : Prop extends Division q.top q.kids where
  many : 2 ≤ q.kids.length

inductive Layout (tip : Mask n → Prop) (rule : Branch n → Prop) : Mask n → Book n → Prop
  | leaf {A} (ha : Live A) (ht : tip A) : Layout tip rule A []
  | node {q : Branch n} {f : Mask n → Book n} (hq : q.Legal) (hr : rule q)
      (hs : ∀ A ∈ q.kids, Layout tip rule A (f A)) :
      Layout tip rule q.top (q :: q.kids.flatMap f)
end ConstrainedForest.Strata

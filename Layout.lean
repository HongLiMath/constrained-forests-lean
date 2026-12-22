import Division
/-! A preorder list of mergers, certified inductively. It can represent
even a hierarchy obtained by refining tied prices. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal
variable {n : Nat} {P B A : Mask n} {L : Book n} {q : Branch n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop} {u : Table n}

theorem Branch.Legal.nonempty (h : q.Legal) : Live q.top := by
  obtain ⟨A,ha⟩ := List.exists_mem_of_ne_nil (l:=q.kids) (by
    have := h.many; intro he; rw [he] at this; contradiction)
  obtain ⟨x,hx⟩ := h.live A ha
  exact ⟨x,h.below _ ha x hx⟩

def Branch.k (q : Branch n) := (q.kids.length : Rat)
def Branch.tax (q : Branch n) (f : Rat → Rat) := (q.k-1)*f q.p
def Branch.weight (q : Branch n) := q.k*q.p

theorem Branch.Legal.arity_ge (h : q.Legal) : 2 ≤ q.k := by
  unfold Branch.k
  have := h.many
  exact_mod_cast this

theorem Branch.Legal.weight_bound (h : q.Legal) (hp : 0 ≤ q.p) :
    q.p ≤ q.tax id ∧ q.weight ≤ 2*q.tax id := by
  have hk := h.arity_ge
  have := Rat.mul_le_mul_of_nonneg_right hk hp
  simp only [Branch.weight,Branch.tax,id]
  grind

namespace Layout
variable (h : Layout tip rule B L)
include h
theorem live : Live B := by
  cases h with
  | leaf ha => exact ha
  | node hq => exact hq.nonempty
theorem member : ∀ q ∈ L, sub q.top B ∧ q.Legal ∧ rule q := by
  induction h with
  | leaf => simp
  | @node q f hq hr _ ih =>
    intro r hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact ⟨sub_refl _,hq,hr⟩
    · obtain ⟨A,ha,hh⟩ := List.mem_flatMap.mp hm
      obtain ⟨he,hf⟩ := ih A ha r hh
      exact ⟨sub_trans he (hq.below _ ha),hf⟩
theorem change (hr : ∀ q ∈ L, rule q → rule' q) : Layout tip rule' B L := by
  induction h with
  | leaf ha ht => exact .leaf ha ht
  | @node q f hq hw _ ih =>
    refine .node hq (hr _ List.mem_cons_self hw) ?_
    intro A ha
    exact ih A ha (fun r hm => hr _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,hm⟩)))
theorem lift_sum (F : Mask n → Rat) (hz : ∀ A, sub A B → Live A → tip A → F A = 0) :
    rs L (fun q => F q.top - rs q.kids F) = F B := by
  induction h with
  | leaf ha ht => exact (hz _ (sub_refl _) ha ht).symm
  | @node q f hq _ _ ih =>
    rw [rs_cons,rs_flat,rs_congr (xs:=q.kids) (g:=F)
      (fun A ha => ih A ha (fun C hs => hz _ (sub_trans hs (hq.below _ ha))))]
    grind
theorem descend {F : Mask n → Rat} {g : Branch n → Rat}
    (ht : ∀ A, sub A B → Live A → tip A → 0 ≤ F A)
    (hh : ∀ q ∈ L, g q + rs q.kids F ≤ F q.top) : rs L g ≤ F B := by
  induction h with
  | leaf ha he => exact ht _ (sub_refl _) ha he
  | @node q f hq _ _ ih =>
    rw [rs_cons,rs_flat]
    refine Rat.le_trans (price_add Rat.le_refl ?_) (hh q List.mem_cons_self)
    exact rs_mono (fun A ha => ih A ha (fun C hs => ht _ (sub_trans hs (hq.below _ ha)))
      (fun r hm => hh _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,ha,hm⟩))))
end Layout

def ZeroOn (u : Table n) (A : Mask n) :=
  ∀ x y, A x = true → A y = true → u x y = 0

structure Levelled (u : Table n) (q : Branch n) : Prop where
  pos : 0 < q.p
  close : ∀ x y, q.top x = true → q.top y = true → u x y ≤ q.p
  apart : ∀ A ∈ q.kids, ∀ C ∈ q.kids, A ≠ C →
    ∀ x y, A x = true → C y = true → u x y = q.p

structure Exact (u : Table n) (q : Branch n) : Prop extends Levelled u q where
  strict : ∀ A ∈ q.kids, ∀ x y, A x = true → A y = true → u x y < q.p

theorem Levelled.attained (h : Levelled u q) (hl : q.Legal) :
    ∃ x y, q.top x = true ∧ q.top y = true ∧ u x y = q.p := by
  obtain ⟨x,hx⟩ := hl.nonempty
  obtain ⟨A,ha,hx'⟩ := hl.covers _ hx
  obtain ⟨C,hc,hd⟩ := hl.other hl.many ha
  obtain ⟨y,hy⟩ := hl.live C hc
  exact ⟨x,y,hx,hl.below _ hc y hy,h.apart _ ha _ hc (Ne.symm hd) x y hx' hy⟩

abbrev History (u : Table n) := Layout (ZeroOn u) (Levelled u)
abbrev Initial (u : Table n) := Layout (ZeroOn u) (Exact u)

theorem initial_history (h : Initial u B L) : History u B L :=
  h.change fun _ _ he => he.toLevelled

end ConstrainedForest.Strata

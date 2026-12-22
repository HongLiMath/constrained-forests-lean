import InitialMergers
/-! A partition of a block can be stored by its child masks or by
a union-find relation on the terminal indices. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal Planar BSet
variable {n : Nat} {P A C : Mask n} {xs : List (Mask n)}
    {B D : Group n} {q : Branch n} {x y : Fin n}

namespace Strata.Division
variable (h : Division P xs)
include h
theorem together (ha : A ∈ xs) (hx : A x = true) (hy : A y = true) :
    (atoms xs).cell x y = true := by
  apply (signature_iff _ _ _).mpr
  intro C hc
  by_cases hd : A=C
  · rw [← hd,hx,hy]
  · rw [h.disjoint ha hc hd x hx,h.disjoint ha hc hd y hy]

theorem same_set (ha : A ∈ xs) (hc : C ∈ xs) (hx : A x = true)
    (hy : C y = true) (he : (atoms xs).cell x y = true) : A=C :=
  h.separate _ ha _ hc y (((signature_iff _ _ _).mp he A ha).symm.trans hx) hy

theorem ranks (D : Group n) (he : ∀ A ∈ xs, ∀ x y, A x = true → A y = true → D.cell x y = true)
    (hf : ∀ x y, P x = true → P y = true → D.cell x y = true →
      (atoms xs).cell x y = true) : D.rank P = (xs.length : Rat) := by
  rw [← h.rank_sum D (fun A ha C hc a b hx hy hh =>
    h.same_set ha hc hx hy (hf _ _ (h.below A ha _ hx) (h.below C hc _ hy) hh))]
  have ht : ∀ A ∈ xs, D.rank A = 1 := by
    intro A ha
    obtain ⟨a,hx⟩ := h.live _ ha
    exact D.rank_one hx (fun _ hy => he _ ha a _ hx hy)
  rw [rs_congr ht,rs_const,Rat.mul_one]

theorem tally : (atoms xs).rank P = (xs.length:Rat) :=
  h.ranks _ (fun _ ha _ _ hx hy => h.together ha hx hy) (fun _ _ _ _ he => he)
end Strata.Division

def Strata.Branch.classes (q : Branch n) : Group n := (atoms q.kids).cache
@[simp] theorem Strata.Branch.classes_eq (q : Branch n) : q.classes = atoms q.kids := Blocks.cache_eq _

theorem Strata.Branch.Legal.rank_eq (h : q.Legal) : q.classes.rank q.top = q.k := by
  rw [q.classes_eq]; exact h.tally

namespace Blocks
def slice (B : Group n) (P : Mask n) (x : Fin n) : Mask n := tab (cap P (B.cell x))
def slices (B : Group n) (P : Mask n) :=
  Near.uniq (((List.finRange n).filter P).map (B.slice P))
def quotientBranch (B : Group n) (P : Mask n) : Branch n := ⟨P,B.slices P,0⟩

@[simp] theorem in_slice : B.slice P x y = true ↔ P y = true ∧ B.cell x y = true := by
  simp [slice,cap]
theorem slice_mem : A ∈ B.slices P ↔ ∃ x, P x = true ∧ B.slice P x = A := by
  simp [slices,mem_all]
theorem slice_center (ha : A ∈ B.slices P) (hx : A x = true) : P x = true ∧ B.slice P x = A := by
  obtain ⟨a,_,rfl⟩ := slice_mem.mp ha
  obtain ⟨hu,hv⟩ := in_slice.mp hx
  exact ⟨hu,by rw [slice,slice,← B.congr a x hv]⟩

theorem slice_division (B : Group n) (P : Mask n) : Division P (B.slices P) := by
  refine ⟨Near.uniq_nodup _,?_,?_,?_,?_⟩
  · intro A ha
    obtain ⟨x,hx,rfl⟩ := slice_mem.mp ha
    exact ⟨x,in_slice.mpr ⟨hx,B.refl _⟩⟩
  · exact fun _ ha _ hx => (slice_center ha hx).1
  · intro x hx
    exact ⟨_,slice_mem.mpr ⟨x,hx,rfl⟩,in_slice.mpr ⟨hx,B.refl _⟩⟩
  · exact fun _ ha _ hc _ hx hy => (slice_center ha hx).2.symm.trans (slice_center hc hy).2

theorem slice_cell (ha : A ∈ B.slices P) (hx : A x = true) (hy : A y = true) :
    B.cell x y = true := by
  rw [← (slice_center ha hx).2] at hy
  exact (in_slice.mp hy).2
theorem slice_related (hx : P x = true) (hy : P y = true) (he : B.cell x y = true) :
    (atoms (B.slices P)).cell x y = true :=
  (B.slice_division P).together (slice_mem.mpr ⟨_,hx,rfl⟩)
    (in_slice.mpr ⟨hx,B.refl _⟩) (in_slice.mpr ⟨hy,he⟩)

theorem quotient_rank (B : Group n) (P : Mask n) :
    (B.quotientBranch P).k = B.rank P :=
  ((B.slice_division P).ranks B (fun _ ha _ _ hx hy => slice_cell ha hx hy)
    (fun _ _ hx hy hh => slice_related hx hy hh)).symm

theorem quotient_legal (h : ¬ One P B) : (B.quotientBranch P).Legal := by
  have hw : ∃ a b, P a = true ∧ P b = true ∧ B.cell a b = false := by
    apply Classical.byContradiction
    intro he
    apply h
    intro a b ha hb
    cases ht : B.cell a b with
    | false => exact False.elim (he ⟨a,b,ha,hb,ht⟩)
    | true => rfl
  obtain ⟨a,b,ha,hb,he⟩ := hw
  have hd := B.slice_division P
  exact ⟨hd,hd.arity ha hb (fun _ hs hx hy => Bool.noConfusion
    (he.symm.trans (slice_cell hs hx hy)))⟩

theorem two_rank (h : ¬ One P B) : 2 ≤ B.rank P :=
  (B.quotient_rank P) ▸ (quotient_legal h).arity_ge

theorem quotient_owns (h : ¬ One P B) :
    (B.quotientBranch P).owns (some x) (some y) = true ↔
    P x = true ∧ P y = true ∧ B.cell x y = false := by
  have hl := quotient_legal h
  constructor
  · intro he
    obtain ⟨a,b,A,C,ha,hb,ha',hc',hd,hx,hy⟩ := hl.endpoints he
    have := Option.some.inj ha; subst a
    have := Option.some.inj hb; subst b
    have hu : P x = true := hl.below _ ha' _ hx
    have hv : P y = true := hl.below _ hc' _ hy
    exact ⟨hu,hv,Bool.eq_false_iff.mpr fun hh => hd
      (hl.same_set ha' hc' hx hy (slice_related hu hv hh))⟩
  · rintro ⟨hx,hy,hd⟩
    obtain ⟨A,ha,hx'⟩ := hl.covers x hx
    obtain ⟨C,hc,hy'⟩ := hl.covers y hy
    refine hl.owns_of ha hc ?_ hx' hy'
    rintro rfl
    exact Bool.noConfusion (hd.symm.trans (slice_cell ha hx' hy'))
end Blocks
end ConstrainedForest

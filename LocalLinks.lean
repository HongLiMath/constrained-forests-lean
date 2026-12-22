import PriceCounts
/-! The local edge predicate, including repeated links and loops. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal Off
variable {n : Nat} {B A : Mask n} {u : Table n} {L : Book n}
    {q : Branch n} {x y : Node n}

def both (B : Mask n) (x y : Node n) := up B x && up B y
def Branch.owns (q : Branch n) (x y : Node n) :=
  both q.top x y && !(q.kids.any (fun A => both A x y))
def pairFee (u : Table n) : Node n → Node n → Rat
  | some a, some b => u a b
  | _,_ => 0

theorem up_sub (h : sub A B) : sub (up A) (up B) := by
  rintro (_|x) hx
  · contradiction
  · exact h _ hx
theorem Division.up_count {xs : List (Mask n)} (h : Division B xs) (x : Node n) :
    rs xs (fun A => ind (up A x)) = ind (up B x) := by
  cases x with
  | none => exact rs_zero _
  | some x => exact h.count x

theorem Branch.Legal.one (h : q.Legal) {A C : Mask n}
    (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hx : up A x = true) (hy : up C x = true) :
    A=C := by
  cases x with
  | none => contradiction
  | some x => exact h.separate _ ha _ hc x hx hy

theorem Branch.Legal.both_sum (h : q.Legal) (x y : Node n) :
    ind (q.owns x y) = ind (both q.top x y) - rs q.kids (fun A => ind (both A x y)) := by
  unfold Branch.owns
  cases he : q.kids.any (fun A => both A x y) with
  | false =>
    have hz : ∀ A ∈ q.kids, ind (both A x y) = 0 := by
      intro A ha
      have hw : both A x y = false := Bool.eq_false_iff.mpr (fun ht =>
        Bool.noConfusion (he.symm.trans (List.any_eq_true.mpr ⟨A,ha,ht⟩)))
      rw [hw,ind_false]
    rw [rs_eq_zero hz]; simp; grind
  | true =>
    obtain ⟨A,ha,hxy⟩ := List.any_eq_true.mp he
    obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp hxy
    have ht : both q.top x y = true := Bool.and_eq_true _ _ |>.mpr
      ⟨up_sub (h.below _ ha) _ hx,up_sub (h.below _ ha) _ hy⟩
    rw [rs_single h.unique ha]
    · simp only [hxy,ht]; change (0:Rat) = 1 - 1; grind
    · intro C hc hd
      have hw : both C x y = false := Bool.eq_false_iff.mpr fun he' =>
        hd (h.one hc ha ((Bool.and_eq_true _ _).mp he').1 hx)
      simp [hw]

theorem bit_cross (a b : Bool) :
    ind (a != b) = ind a + ind b - 2*ind (a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem Branch.Legal.cut (h : q.Legal) (x y : Node n) :
    rs q.kids (fun A => ind (up A x != up A y)) =
      ind (up q.top x != up q.top y) + 2*ind (q.owns x y) := by
  simp only [bit_cross,rs_sub,rs_add,rs_smul,h.up_count,h.both_sum,both]
  grind

theorem Branch.Legal.endpoints (h : q.Legal) (he : q.owns x y = true) :
    ∃ a b A C, x = some a ∧ y = some b ∧ A ∈ q.kids ∧ C ∈ q.kids ∧
      A ≠ C ∧ A a = true ∧ C b = true := by
  obtain ⟨hxy,hn⟩ := (Bool.and_eq_true _ _).mp he
  obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp hxy
  cases x with
  | none => contradiction
  | some a =>
    cases y with
    | none => contradiction
    | some b =>
      obtain ⟨A,ha,hx'⟩ := h.covers a hx
      obtain ⟨C,hc,hy'⟩ := h.covers b hy
      refine ⟨a,b,A,C,rfl,rfl,ha,hc,?_,hx',hy'⟩
      rintro rfl
      have h1 : (q.kids.any (fun S => both S (some a) (some b))) = true :=
        List.any_eq_true.mpr ⟨A,ha,(Bool.and_eq_true _ _).mpr ⟨hx',hy'⟩⟩
      rw [h1] at hn; contradiction

theorem Branch.Legal.owns_of (h : q.Legal) {A C : Mask n} {a b : Fin n}
    (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C) (hx : A a = true) (hy : C b = true) :
    q.owns (some a) (some b) = true := by
  refine (Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨h.below _ ha _ hx,h.below _ hc _ hy⟩,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨U,hu,he⟩ := List.any_eq_true.mp he
  obtain ⟨he1,he2⟩ := (Bool.and_eq_true _ _).mp he
  exact hd ((h.separate _ ha _ hu a hx he1).trans (h.separate _ hu _ hc b he2 hy))

theorem Levelled.price (h : Levelled u q) (hl : q.Legal) (he : q.owns x y = true) :
    pairFee u x y = q.p := by
  obtain ⟨a,b,A,C,rfl,rfl,ha,hc,hd,hx,hy⟩ := hl.endpoints he
  exact h.apart _ ha _ hc hd _ _ hx hy
end ConstrainedForest.Strata

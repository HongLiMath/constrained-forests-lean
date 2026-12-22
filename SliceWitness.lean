import ZeroSlices
/-! A block exports one cut value on all attachments. Its vertices
of the opposite value collectively have zero requirement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
structure Slice (X A : I.Cut) (b : Bool) : Prop where
  zero : I.f (cap A (against X b)) = false
  contacts : ∀ e ∈ xs, e.across A = true → up X e.src = b

def Uncut (X : I.Cut) := ∀ e ∈ xs, up X e.src = up X e.dst
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

variable {X : I.Cut} {b : Bool} {c : BSet I.Cut} {es : List (Link I)}

theorem Slice.uniform (hu : Uncut xs X) (hx : ∀ i, A i = true → X i = b) :
    Slice xs X A b := by
  constructor
  · have he : cap A (against X b) = BSet.nil := by
      funext i
      cases hi : A i with
      | false => simp [cap,hi,BSet.nil]
      | true => simp [cap,hi,against,hx _ hi,BSet.nil]
    rw [he]
    exact I.proper.empty
  · intro i hi he
    have hh : ∀ a, up A a = true → up X a = b := by
      rintro (_|a) ha
      · contradiction
      · exact hx a ha
    by_cases hs : up A i.src = true
    · exact hh _ hs
    · rw [hu i hi]
      exact hh _ (by unfold Link.across at he; grind)

theorem Link.child_entry (hl : q.Legal) (he : e.across q.top = true) :
    ∃ A ∈ q.kids, e.across A = true := by
  have hh := Link.single_entry hl e
  change e.enters q = true at he
  rw [he,ind_true] at hh
  apply Classical.byContradiction
  intro h0
  have h1 : ∀ A ∈ q.kids, ind (true && e.across A) = 0 := by
    intro A ha
    have ht := Bool.eq_false_iff.mpr (fun hx => h0 ⟨A,ha,hx⟩)
    simp [ht]
  rw [rs_eq_zero h1] at hh
  exact (by decide +kernel : (0:Rat) ≠ 1) hh

theorem constant_on_piece (hj : Joins P (kidGraph P es)) (hu : InSet xs es)
    (hs : ∀ A ∈ P, Slice xs X A (c A)) : Constant P c := by
  apply hj
  intro A ha C hc he
  obtain ⟨_,_,_,i,hi,hx,hy⟩ := kid_adj.mp he
  exact ((hs _ ha).contacts i (hu i hi) hx).symm.trans ((hs _ hc).contacts i (hu i hi) hy)

theorem combine_slices (hd : Division (unite P) P)
    (hs : ∀ A ∈ P, Slice xs X A (c A)) (hc : Constant P c) :
    I.f (cap (unite P) (against X (P.any c))) = false := by
  apply I.proper.list_slices hd
  intro A ha
  rw [hc.label ha]
  exact (hs _ ha).zero
end ConstrainedForest.Instance.TrailSystem

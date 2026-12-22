import PreorderScan
/-! Specialize the scan to actual chosen links. A future merger cannot
supply an attachment at an earlier top. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def selectAt (N : PairSolver I) (xs : List (Link I)) (q : Branch I.n) := H.largeChoice d M xs q N
def prefixAt (N : PairSolver I) := prior (H.selectAt d M N) (H.book d) []
def largeSelection (N : PairSolver I) : Choice I := runBook (H.selectAt d M N) (H.book d) []
def largeLinks (N : PairSolver I) := H.allChosen d (H.largeSelection d M N)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

theorem Link.cannot_enter {r : Branch I.n} (h : q=r ∨ Earlier q r)
    (he : e.localAt r = true) : ¬e.enters q = true := by
  rcases h with rfl|⟨_,hh⟩
  · exact fun hx => Bool.noConfusion ((e.entry_unowned hx).symm.trans he)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp he).1
  rcases hh with hh|hh
  · simp [enters,up_sub hh _ ha,up_sub hh _ hb]
  · have ht := up_disj (I:=I) (disj_symm hh)
    simp [enters,ht _ ha,ht _ hb]
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

omit hq in
theorem selection_ok : H.Acceptable d M (H.largeSelection d M N) := by
  refine ⟨?_,?_,?_⟩
  · exact fun r hr => (h.local_forest hm hr hn (H.prefixAt d M N r)).unique
  · exact fun r hr => (h.local_forest hm hr hn (H.prefixAt d M N r)).uses
  · exact fun r hr => (h.local_forest hm hr hn (H.prefixAt d M N r)).limit

theorem visible_entry (he : e.enters q = true) :
    e ∈ H.prefixAt d M N q ↔ e ∈ H.largeLinks d M N := by
  have hs := fun (a : Branch I.n) (_ : a ∈ H.book d) (b : Branch I.n)
      (hb' : b ∈ H.book d) (hu : a=b ∨ Earlier a b)
      (ys : List (Link I)) (i : Link I) (hi : i ∈ H.selectAt d M N ys b) =>
    Link.cannot_enter hu (h.aug_local hb' (h.allowed_sub hb' _
      ((h.local_forest hm hb' hn ys).uses _ hi))).1
  exact visible (H.selectAt d M N) (seen:=fun q e => e.enters q = true)
    h.coarse.preorder hs [] q hq e he

theorem visible_attachments :
    attached (H.prefixAt d M N q) q = attached (H.largeLinks d M N) q := by
  funext A
  apply Bool.eq_iff_iff.mpr
  simp only [attached,List.any_eq_true,Bool.and_eq_true]
  exact ⟨fun ⟨i,hi,he,ha⟩ => ⟨i,(h.visible_entry hm hq hn he).mp hi,he,ha⟩,
    fun ⟨i,hi,he,ha⟩ => ⟨i,(h.visible_entry hm hq hn he).mpr hi,he,ha⟩⟩
end Placed
end ConstrainedForest.Instance.TrailSystem
